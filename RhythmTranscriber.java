import javax.sound.sampled.AudioFormat;
import javax.sound.sampled.AudioSystem;
import javax.sound.sampled.LineUnavailableException;
import javax.sound.sampled.SourceDataLine;
import javax.swing.AbstractAction;
import javax.swing.BorderFactory;
import javax.swing.Box;
import javax.swing.BoxLayout;
import javax.swing.JButton;
import javax.swing.JComponent;
import javax.swing.JFrame;
import javax.swing.JLabel;
import javax.swing.JOptionPane;
import javax.swing.JPanel;
import javax.swing.JScrollPane;
import javax.swing.JTextArea;
import javax.swing.JTextField;
import javax.swing.KeyStroke;
import javax.swing.SwingConstants;
import javax.swing.SwingUtilities;
import java.awt.BasicStroke;
import java.awt.BorderLayout;
import java.awt.Color;
import java.awt.Dimension;
import java.awt.FlowLayout;
import java.awt.Font;
import java.awt.FontMetrics;
import java.awt.Graphics;
import java.awt.Graphics2D;
import java.awt.GridLayout;
import java.awt.RenderingHints;
import java.awt.event.ActionEvent;
import java.awt.event.KeyEvent;
import java.awt.geom.AffineTransform;
import java.awt.geom.CubicCurve2D;
import java.awt.geom.Ellipse2D;
import java.awt.geom.Line2D;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;

/**
 * 空白鍵節拍辨識器 (RhythmTranscriber)
 *
 * 功能流程：
 * 1. 啟動後詢問速度 (BPM)。
 * 2. 依據輸入的速度播放一個小節的四分音符（4 拍預備拍，第 1 拍為強拍）。
 * 3. 預備拍結束後，使用者以「空白鍵」打出想要的節拍（打拍時無額外音效）。
 * 4. 按 Enter 或點「停止並輸出音符」後，程式會在樂譜區繪製真實的音符圖案，並同步輸出文字結果。
 *
 * 編譯與執行：
 * javac -encoding UTF-8 RhythmTranscriber.java
 * java RhythmTranscriber
 */
public class RhythmTranscriber extends JFrame {

    private enum State {
        IDLE,       // 等待輸入速度
        COUNT_IN,   // 播放 1 小節預備拍
        RECORDING,  // 接收空白鍵打拍
        DONE        // 已完成並輸出結果
    }

    private static class NoteSpec {
        final String name;
        final String shortLabel;
        final String symbol;
        final double beats;
        final boolean filled;
        final boolean hasStem;
        final int flagCount;
        final boolean dotted;

        NoteSpec(String name, String shortLabel, String symbol, double beats,
                 boolean filled, boolean hasStem, int flagCount, boolean dotted) {
            this.name = name;
            this.shortLabel = shortLabel;
            this.symbol = symbol;
            this.beats = beats;
            this.filled = filled;
            this.hasStem = hasStem;
            this.flagCount = flagCount;
            this.dotted = dotted;
        }
    }

    // 由長到短排列的常見音符對照表
    private static final NoteSpec[] NOTE_SPECS = {
        new NoteSpec("全音符", "全(4)", "𝅝", 4.0, false, false, 0, false),
        new NoteSpec("附點二分音符", "附二(3)", "𝅗𝅥.", 3.0, false, true, 0, true),
        new NoteSpec("二分音符", "二(2)", "𝅗𝅥", 2.0, false, true, 0, false),
        new NoteSpec("附點四分音符", "附四(1.5)", "♩.", 1.5, true, true, 0, true),
        new NoteSpec("四分音符", "四(1)", "♩", 1.0, true, true, 0, false),
        new NoteSpec("附點八分音符", "附八(0.75)", "♪.", 0.75, true, true, 1, true),
        new NoteSpec("八分音符", "八(0.5)", "♪", 0.5, true, true, 1, false),
        new NoteSpec("十六分音符", "十六(0.25)", "𝅘𝅥𝅯", 0.25, true, true, 2, false)
    };

    private static final int SAMPLE_RATE = 44100;
    private static final int BEATS_PER_MEASURE = 4;
    private static final double MIN_TAP_INTERVAL_MS = 45.0; // 防誤觸去抖動

    // 預先合成的預備拍節拍聲 PCM 緩衝
    private final byte[] accentClickPcm;
    private final byte[] normalClickPcm;

    // 介面元件
    private final JTextField bpmField = new JTextField("100", 6);
    private final JButton startButton = new JButton("開始預備拍");
    private final JButton stopButton = new JButton("停止並輸出音符");
    private final JLabel statusLabel = new JLabel("請先輸入速度 (BPM，建議 40–240)，然後按「開始預備拍」", SwingConstants.CENTER);
    private final JLabel tapCountLabel = new JLabel("目前敲擊次數：0", SwingConstants.CENTER);
    private final JLabel[] beatIndicators = new JLabel[BEATS_PER_MEASURE];
    private final NoteScorePanel scorePanel = new NoteScorePanel();
    private final JTextArea resultArea = new JTextArea(7, 52);

    // 狀態與紀錄
    private volatile State state = State.IDLE;
    private int currentBpm = 100;
    private double beatDurationMs = 600.0;
    private final List<Long> tapTimesNanos = new ArrayList<>();
    private boolean spaceHeld = false;
    private volatile int runToken = 0;

    // 視覺顏色
    private static final Color COLOR_BEAT_IDLE = new Color(226, 232, 240);
    private static final Color COLOR_BEAT_ACCENT = new Color(234, 88, 12);
    private static final Color COLOR_BEAT_NORMAL = new Color(37, 99, 235);
    private static final Color COLOR_BEAT_TAP = new Color(22, 163, 74);

    public RhythmTranscriber() {
        super("空白鍵節拍辨識器");

        this.accentClickPcm = synthesizeClick(1200.0, 0.075, 0.90);
        this.normalClickPcm = synthesizeClick(880.0, 0.065, 0.70);

        buildUi();
        setupKeyBindings();

        setDefaultCloseOperation(JFrame.EXIT_ON_CLOSE);
        setMinimumSize(new Dimension(720, 620));
        pack();
        setLocationRelativeTo(null);
    }

    private void buildUi() {
        JPanel root = new JPanel(new BorderLayout(12, 12));
        root.setBorder(BorderFactory.createEmptyBorder(16, 18, 16, 18));

        // 頂部：速度輸入與控制按鈕
        JPanel topPanel = new JPanel(new FlowLayout(FlowLayout.CENTER, 10, 4));
        JLabel bpmLabel = new JLabel("速度 (BPM)：");
        bpmLabel.setFont(new Font(Font.SANS_SERIF, Font.BOLD, 15));
        bpmField.setFont(new Font(Font.SANS_SERIF, Font.PLAIN, 15));
        bpmField.setHorizontalAlignment(SwingConstants.CENTER);

        // 避免空白鍵誤觸按鈕，讓按鈕不搶焦點
        startButton.setFocusable(false);
        stopButton.setFocusable(false);
        stopButton.setEnabled(false);

        startButton.addActionListener(e -> startCountIn());
        stopButton.addActionListener(e -> finishRecording());
        bpmField.addActionListener(e -> {
            if (state == State.IDLE || state == State.DONE) {
                startCountIn();
            }
        });

        topPanel.add(bpmLabel);
        topPanel.add(bpmField);
        topPanel.add(startButton);
        topPanel.add(stopButton);

        // 中間：狀態提示 + 四拍視覺燈號
        JPanel centerPanel = new JPanel();
        centerPanel.setLayout(new BoxLayout(centerPanel, BoxLayout.Y_AXIS));

        statusLabel.setFont(new Font(Font.SANS_SERIF, Font.BOLD, 16));
        statusLabel.setAlignmentX(CENTER_ALIGNMENT);

        tapCountLabel.setFont(new Font(Font.SANS_SERIF, Font.PLAIN, 13));
        tapCountLabel.setForeground(new Color(71, 85, 105));
        tapCountLabel.setAlignmentX(CENTER_ALIGNMENT);

        JPanel beatsPanel = new JPanel(new GridLayout(1, BEATS_PER_MEASURE, 14, 0));
        beatsPanel.setBorder(BorderFactory.createEmptyBorder(8, 40, 8, 40));
        beatsPanel.setMaximumSize(new Dimension(520, 86));

        for (int i = 0; i < BEATS_PER_MEASURE; i++) {
            JLabel box = new JLabel(String.valueOf(i + 1), SwingConstants.CENTER);
            box.setOpaque(true);
            box.setBackground(COLOR_BEAT_IDLE);
            box.setForeground(new Color(51, 65, 85));
            box.setFont(new Font(Font.SANS_SERIF, Font.BOLD, 24));
            box.setBorder(BorderFactory.createLineBorder(new Color(148, 163, 184), 1));
            box.setPreferredSize(new Dimension(80, 64));
            beatIndicators[i] = box;
            beatsPanel.add(box);
        }

        centerPanel.add(statusLabel);
        centerPanel.add(Box.createVerticalStrut(4));
        centerPanel.add(tapCountLabel);
        centerPanel.add(Box.createVerticalStrut(6));
        centerPanel.add(beatsPanel);

        // 底部：上方樂譜圖案區 + 下方詳細文字紀錄區
        JPanel outputPanel = new JPanel(new BorderLayout(0, 8));

        JScrollPane scoreScrollPane = new JScrollPane(scorePanel);
        scoreScrollPane.setPreferredSize(new Dimension(660, 165));
        scoreScrollPane.setBorder(BorderFactory.createTitledBorder("音符樂譜（向量繪製）"));
        scoreScrollPane.getVerticalScrollBar().setUnitIncrement(16);

        resultArea.setEditable(false);
        resultArea.setFocusable(false);
        resultArea.setFont(new Font(Font.MONOSPACED, Font.PLAIN, 13));
        resultArea.setLineWrap(true);
        resultArea.setWrapStyleWord(true);
        resultArea.setBorder(BorderFactory.createEmptyBorder(6, 10, 6, 10));
        resultArea.setText("使用方式：\n"
            + "1. 在上方輸入速度 (BPM) 後按下「開始預備拍」。\n"
            + "2. 聽完一個小節（4 拍）的四分音符預備拍。\n"
            + "3. 使用「空白鍵」打出你想要的節拍。\n"
            + "4. 打完後按下 Enter 或「停止並輸出音符」，即可在上方看到真實音符樂譜與下方詳細時間。");

        JScrollPane textScrollPane = new JScrollPane(resultArea);
        textScrollPane.setBorder(BorderFactory.createTitledBorder("詳細資訊與文字輸出"));

        outputPanel.add(scoreScrollPane, BorderLayout.NORTH);
        outputPanel.add(textScrollPane, BorderLayout.CENTER);

        root.add(topPanel, BorderLayout.NORTH);
        root.add(centerPanel, BorderLayout.CENTER);
        root.add(outputPanel, BorderLayout.SOUTH);
        setContentPane(root);
    }

    private void setupKeyBindings() {
        JComponent rootPane = getRootPane();

        // 空白鍵按下
        rootPane.getInputMap(JComponent.WHEN_IN_FOCUSED_WINDOW).put(
            KeyStroke.getKeyStroke(KeyEvent.VK_SPACE, 0, false), "spacePressed");
        rootPane.getActionMap().put("spacePressed", new AbstractAction() {
            @Override
            public void actionPerformed(ActionEvent e) {
                if (!spaceHeld) {
                    spaceHeld = true;
                    onSpaceTap();
                }
            }
        });

        // 空白鍵放開（避免長按觸發連打）
        rootPane.getInputMap(JComponent.WHEN_IN_FOCUSED_WINDOW).put(
            KeyStroke.getKeyStroke(KeyEvent.VK_SPACE, 0, true), "spaceReleased");
        rootPane.getActionMap().put("spaceReleased", new AbstractAction() {
            @Override
            public void actionPerformed(ActionEvent e) {
                spaceHeld = false;
            }
        });

        // Enter 結束錄製
        rootPane.getInputMap(JComponent.WHEN_IN_FOCUSED_WINDOW).put(
            KeyStroke.getKeyStroke(KeyEvent.VK_ENTER, 0, false), "enterPressed");
        rootPane.getActionMap().put("enterPressed", new AbstractAction() {
            @Override
            public void actionPerformed(ActionEvent e) {
                if (state == State.RECORDING) {
                    finishRecording();
                }
            }
        });
    }

    private void startCountIn() {
        int parsedBpm;
        try {
            parsedBpm = Integer.parseInt(bpmField.getText().trim());
        } catch (NumberFormatException ex) {
            JOptionPane.showMessageDialog(this, "請輸入有效的整數速度 (BPM)！", "輸入錯誤", JOptionPane.WARNING_MESSAGE);
            bpmField.requestFocusInWindow();
            return;
        }

        if (parsedBpm < 30 || parsedBpm > 300) {
            JOptionPane.showMessageDialog(this, "速度建議介於 30 到 300 BPM 之間。", "範圍錯誤", JOptionPane.WARNING_MESSAGE);
            bpmField.requestFocusInWindow();
            return;
        }

        this.currentBpm = parsedBpm;
        this.beatDurationMs = 60000.0 / currentBpm;
        this.tapTimesNanos.clear();
        this.spaceHeld = false;
        this.state = State.COUNT_IN;
        final int token = ++runToken;

        bpmField.setEnabled(false);
        startButton.setEnabled(false);
        stopButton.setEnabled(false);
        resetBeatIndicators();
        scorePanel.setNotes(Collections.emptyList(), "預備拍播放中，完成後請用空白鍵打拍子...");
        tapCountLabel.setText("目前敲擊次數：0");
        statusLabel.setForeground(Color.BLACK);
        statusLabel.setText("預備拍播放中（速度 " + currentBpm + " BPM，共 4 拍）...");
        resultArea.setText("請聆聽這個小節的四分音符預備拍，結束後馬上用空白鍵打拍子...");

        getRootPane().requestFocusInWindow();

        Thread countInThread = new Thread(() -> runCountInSequence(token), "CountIn-Thread");
        countInThread.setDaemon(true);
        countInThread.start();
    }

    private void runCountInSequence(int token) {
        long beatNanos = Math.round(beatDurationMs * 1_000_000.0);
        long startNanos = System.nanoTime();

        for (int beat = 0; beat < BEATS_PER_MEASURE; beat++) {
            if (token != runToken) {
                return;
            }
            long targetNanos = startNanos + beat * beatNanos;
            sleepUntil(targetNanos);

            final int beatIndex = beat;
            playPcmAsync(beat == 0 ? accentClickPcm : normalClickPcm);
            SwingUtilities.invokeLater(() -> highlightBeat(beatIndex, beatIndex == 0 ? COLOR_BEAT_ACCENT : COLOR_BEAT_NORMAL));
        }

        // 等完第 4 拍的完整時值後，切換為錄製狀態
        sleepUntil(startNanos + BEATS_PER_MEASURE * beatNanos);
        if (token != runToken) {
            return;
        }

        SwingUtilities.invokeLater(() -> {
            resetBeatIndicators();
            state = State.RECORDING;
            stopButton.setEnabled(true);
            scorePanel.setNotes(Collections.emptyList(), "錄製中：請敲擊空白鍵，完成後按 Enter 產生音符圖案");
            statusLabel.setText("請用「空白鍵」打拍子！打完請按 Enter 或點「停止並輸出音符」");
            statusLabel.setForeground(new Color(22, 101, 52));
            getRootPane().requestFocusInWindow();
        });
    }

    private void onSpaceTap() {
        if (state != State.RECORDING) {
            return;
        }

        long now = System.nanoTime();
        if (!tapTimesNanos.isEmpty()) {
            double deltaMs = (now - tapTimesNanos.get(tapTimesNanos.size() - 1)) / 1_000_000.0;
            if (deltaMs < MIN_TAP_INTERVAL_MS) {
                return;
            }
        }

        tapTimesNanos.add(now);

        int count = tapTimesNanos.size();
        tapCountLabel.setText("目前敲擊次數：" + count);

        int indicatorIdx = (count - 1) % BEATS_PER_MEASURE;
        highlightBeat(indicatorIdx, COLOR_BEAT_TAP);
    }

    private void finishRecording() {
        if (state != State.RECORDING) {
            return;
        }

        long stopNanos = System.nanoTime();
        state = State.DONE;
        runToken++;

        bpmField.setEnabled(true);
        startButton.setEnabled(true);
        stopButton.setEnabled(false);
        statusLabel.setForeground(Color.BLACK);
        resetBeatIndicators();

        if (tapTimesNanos.isEmpty()) {
            statusLabel.setText("未偵測到空白鍵敲擊，請再試一次。");
            scorePanel.setNotes(Collections.emptyList(), "尚未記錄到任何拍子");
            resultArea.setText("沒有記錄到任何拍子。請按下「開始預備拍」重新開始。");
            return;
        }

        List<NoteSpec> transcribed = new ArrayList<>();
        String report = buildTranscriptionReport(stopNanos, transcribed);
        scorePanel.setNotes(transcribed, "");
        statusLabel.setText("辨識完成！可修改速度後再按「開始預備拍」重新錄製。");
        resultArea.setText(report);
        resultArea.setCaretPosition(0);

        System.out.println("\n========================================");
        System.out.println(report);
        System.out.println("========================================");
    }

    private String buildTranscriptionReport(long stopNanos, List<NoteSpec> transcribedOut) {
        StringBuilder sb = new StringBuilder();
        sb.append(String.format("速度：%d BPM（1 拍四分音符 ≈ %.1f ms）%n", currentBpm, beatDurationMs));
        sb.append(String.format("敲擊次數：%d 次%n%n", tapTimesNanos.size()));

        List<Double> rawBeatsList = new ArrayList<>();
        List<Double> rawMsList = new ArrayList<>();

        for (int i = 0; i < tapTimesNanos.size(); i++) {
            long tStart = tapTimesNanos.get(i);
            long tEnd = (i + 1 < tapTimesNanos.size()) ? tapTimesNanos.get(i + 1) : stopNanos;
            double deltaMs = Math.max(0.0, (tEnd - tStart) / 1_000_000.0);
            double rawBeats = deltaMs / beatDurationMs;

            if (i == tapTimesNanos.size() - 1 && rawBeats > 4.0) {
                rawBeats = 4.0;
            }

            NoteSpec matched = quantizeToNote(rawBeats);
            transcribedOut.add(matched);
            rawBeatsList.add(rawBeats);
            rawMsList.add(deltaMs);
        }

        // 以 4/4 拍小節分隔輸出音符符號與名稱
        sb.append("【節拍音符輸出】（以 4/4 拍分小節）\n| ");
        double measureBeats = 0.0;
        double totalBeats = 0.0;
        for (int i = 0; i < transcribedOut.size(); i++) {
            NoteSpec note = transcribedOut.get(i);
            if (measureBeats >= BEATS_PER_MEASURE - 1e-6) {
                sb.append("| ");
                measureBeats = 0.0;
            }
            sb.append(note.symbol).append(" ").append(note.name).append("  ");
            measureBeats += note.beats;
            totalBeats += note.beats;
        }
        sb.append("|\n");
        sb.append(String.format("量化後總拍數：%.2f 拍%n%n", totalBeats));

        // 各音詳細時間對照
        sb.append("【詳細時間與量化結果】\n");
        for (int i = 0; i < transcribedOut.size(); i++) {
            NoteSpec note = transcribedOut.get(i);
            String label = (i == transcribedOut.size() - 1) ? "（至結束）" : "";
            sb.append(String.format("第 %2d 音%s：%7.1f ms（約 %.2f 拍） -> %s %s（%.2f 拍）%n",
                i + 1, label, rawMsList.get(i), rawBeatsList.get(i), note.symbol, note.name, note.beats));
        }

        return sb.toString();
    }

    private NoteSpec quantizeToNote(double rawBeats) {
        NoteSpec best = NOTE_SPECS[0];
        double bestDiff = Math.abs(rawBeats - best.beats);
        for (int i = 1; i < NOTE_SPECS.length; i++) {
            double diff = Math.abs(rawBeats - NOTE_SPECS[i].beats);
            if (diff < bestDiff) {
                bestDiff = diff;
                best = NOTE_SPECS[i];
            }
        }
        return best;
    }

    private void highlightBeat(int activeIndex, Color activeColor) {
        for (int i = 0; i < BEATS_PER_MEASURE; i++) {
            if (i == activeIndex) {
                beatIndicators[i].setBackground(activeColor);
                beatIndicators[i].setForeground(Color.WHITE);
            } else {
                beatIndicators[i].setBackground(COLOR_BEAT_IDLE);
                beatIndicators[i].setForeground(new Color(51, 65, 85));
            }
        }
    }

    private void resetBeatIndicators() {
        for (JLabel label : beatIndicators) {
            label.setBackground(COLOR_BEAT_IDLE);
            label.setForeground(new Color(51, 65, 85));
        }
    }

    private static void sleepUntil(long targetNanos) {
        while (true) {
            long remaining = targetNanos - System.nanoTime();
            if (remaining <= 0) {
                break;
            }
            if (remaining > 2_000_000L) {
                try {
                    Thread.sleep((remaining - 1_000_000L) / 1_000_000L);
                } catch (InterruptedException e) {
                    Thread.currentThread().interrupt();
                    break;
                }
            } else {
                Thread.onSpinWait();
            }
        }
    }

    /**
     * 自訂樂譜畫布：以 Graphics2D 向量繪製五線譜、拍號、小節線與真實音符圖案，
     * 確保在 Windows、macOS、Linux 上都不會出現缺字或方框亂碼。
     */
    private static class NoteScorePanel extends JPanel {
        private static final int LINE_SPACING = 8;
        private static final int STAFF_HEIGHT = LINE_SPACING * 4;
        private static final int ROW_HEIGHT = 122;
        private static final int LEFT_MARGIN = 26;
        private static final int RIGHT_MARGIN = 28;
        private static final int TOP_MARGIN = 46;
        private static final int NOTE_STEP = 68;
        private static final int BAR_GAP = 22;

        private List<NoteSpec> notes = new ArrayList<>();
        private String placeholderText = "完成打拍後，這裡會顯示真實的音符樂譜圖案";

        NoteScorePanel() {
            setBackground(Color.WHITE);
            setOpaque(true);
        }

        void setNotes(List<NoteSpec> newNotes, String placeholder) {
            this.notes = new ArrayList<>(newNotes);
            this.placeholderText = placeholder;
            recalculatePreferredSize();
            revalidate();
            repaint();
        }

        private void recalculatePreferredSize() {
            int width = Math.max(620, getParent() != null ? getParent().getWidth() : 620);
            int rows = Math.max(1, computeRowCount(width));
            int height = Math.max(145, 24 + rows * ROW_HEIGHT);
            setPreferredSize(new Dimension(width - 4, height));
        }

        private int computeRowCount(int width) {
            if (notes.isEmpty()) {
                return 1;
            }
            int x = LEFT_MARGIN + 46;
            int rows = 1;
            double measureBeats = 0.0;

            for (NoteSpec note : notes) {
                if (measureBeats >= BEATS_PER_MEASURE - 1e-6) {
                    x += BAR_GAP;
                    measureBeats = 0.0;
                }
                if (x + NOTE_STEP > width - RIGHT_MARGIN) {
                    rows++;
                    x = LEFT_MARGIN + 26;
                }
                x += NOTE_STEP;
                measureBeats += note.beats;
            }
            return rows;
        }

        @Override
        protected void paintComponent(Graphics g) {
            super.paintComponent(g);
            Graphics2D g2 = (Graphics2D) g.create();
            try {
                g2.setRenderingHint(RenderingHints.KEY_ANTIALIASING, RenderingHints.VALUE_ANTIALIAS_ON);
                g2.setRenderingHint(RenderingHints.KEY_TEXT_ANTIALIASING, RenderingHints.VALUE_TEXT_ANTIALIAS_ON);
                g2.setRenderingHint(RenderingHints.KEY_STROKE_CONTROL, RenderingHints.VALUE_STROKE_PURE);

                int panelWidth = Math.max(580, getWidth());

                if (notes.isEmpty()) {
                    drawStaff(g2, LEFT_MARGIN, panelWidth - RIGHT_MARGIN, TOP_MARGIN);
                    g2.setColor(new Color(100, 116, 139));
                    g2.setFont(new Font(Font.SANS_SERIF, Font.PLAIN, 14));
                    FontMetrics fm = g2.getFontMetrics();
                    int textWidth = fm.stringWidth(placeholderText);
                    g2.drawString(placeholderText, (panelWidth - textWidth) / 2, TOP_MARGIN + STAFF_HEIGHT + 34);
                    return;
                }

                // 計算每個音符的位置並依寬度自動換行
                List<Integer> rowOfNote = new ArrayList<>();
                List<Integer> xOfNote = new ArrayList<>();
                List<Boolean> barBeforeNote = new ArrayList<>();

                int row = 0;
                int x = LEFT_MARGIN + 58;
                double measureBeats = 0.0;

                for (NoteSpec note : notes) {
                    boolean drawBar = false;
                    if (measureBeats >= BEATS_PER_MEASURE - 1e-6) {
                        drawBar = true;
                        x += BAR_GAP;
                        measureBeats = 0.0;
                    }
                    if (x + NOTE_STEP > panelWidth - RIGHT_MARGIN) {
                        row++;
                        x = LEFT_MARGIN + 34;
                        drawBar = false;
                    }
                    rowOfNote.add(row);
                    xOfNote.add(x);
                    barBeforeNote.add(drawBar);

                    x += NOTE_STEP;
                    measureBeats += note.beats;
                }

                int totalRows = row + 1;
                for (int r = 0; r < totalRows; r++) {
                    int staffTop = TOP_MARGIN + r * ROW_HEIGHT;
                    drawStaff(g2, LEFT_MARGIN, panelWidth - RIGHT_MARGIN, staffTop);

                    // 左側起始線
                    g2.setColor(new Color(30, 41, 59));
                    g2.setStroke(new BasicStroke(1.8f));
                    g2.draw(new Line2D.Double(LEFT_MARGIN, staffTop, LEFT_MARGIN, staffTop + STAFF_HEIGHT));

                    // 第 1 行繪製 4/4 拍號
                    if (r == 0) {
                        g2.setFont(new Font(Font.SERIF, Font.BOLD, 18));
                        g2.drawString("4", LEFT_MARGIN + 10, staffTop + 15);
                        g2.drawString("4", LEFT_MARGIN + 10, staffTop + 31);
                    }
                }

                // 繪製小節線、音符圖案與中文名稱
                for (int i = 0; i < notes.size(); i++) {
                    NoteSpec note = notes.get(i);
                    int r = rowOfNote.get(i);
                    int cx = xOfNote.get(i);
                    int staffTop = TOP_MARGIN + r * ROW_HEIGHT;
                    int noteY = staffTop + LINE_SPACING * 2; // 坐在中間第 3 線上

                    if (barBeforeNote.get(i)) {
                        int barX = cx - NOTE_STEP / 2 - 4;
                        g2.setColor(new Color(71, 85, 105));
                        g2.setStroke(new BasicStroke(1.5f));
                        g2.draw(new Line2D.Double(barX, staffTop, barX, staffTop + STAFF_HEIGHT));
                    }

                    drawMusicalNote(g2, cx, noteY, note);

                    // 下方音符名稱與拍數
                    g2.setColor(new Color(30, 41, 59));
                    g2.setFont(new Font(Font.SANS_SERIF, Font.PLAIN, 11));
                    FontMetrics fm = g2.getFontMetrics();
                    String shortName = note.name.replace("音符", "");
                    int nameW = fm.stringWidth(shortName);
                    g2.drawString(shortName, cx - nameW / 2, staffTop + STAFF_HEIGHT + 22);

                    g2.setColor(new Color(100, 116, 139));
                    g2.setFont(new Font(Font.SANS_SERIF, Font.PLAIN, 10));
                    String beatText = formatBeat(note.beats) + "拍";
                    int beatW = g2.getFontMetrics().stringWidth(beatText);
                    g2.drawString(beatText, cx - beatW / 2, staffTop + STAFF_HEIGHT + 36);
                }

                // 結尾雙小節線（細線＋粗線）
                int lastIdx = notes.size() - 1;
                int lastRow = rowOfNote.get(lastIdx);
                int endX = Math.min(panelWidth - RIGHT_MARGIN, xOfNote.get(lastIdx) + 34);
                int endStaffTop = TOP_MARGIN + lastRow * ROW_HEIGHT;
                g2.setColor(new Color(30, 41, 59));
                g2.setStroke(new BasicStroke(1.2f));
                g2.draw(new Line2D.Double(endX - 5, endStaffTop, endX - 5, endStaffTop + STAFF_HEIGHT));
                g2.setStroke(new BasicStroke(3.2f));
                g2.draw(new Line2D.Double(endX, endStaffTop, endX, endStaffTop + STAFF_HEIGHT));
            } finally {
                g2.dispose();
            }
        }

        private void drawStaff(Graphics2D g2, int xStart, int xEnd, int staffTop) {
            g2.setColor(new Color(148, 163, 184));
            g2.setStroke(new BasicStroke(1.0f));
            for (int i = 0; i < 5; i++) {
                int y = staffTop + i * LINE_SPACING;
                g2.draw(new Line2D.Double(xStart, y, xEnd, y));
            }
        }

        private void drawMusicalNote(Graphics2D g2, double cx, double cy, NoteSpec note) {
            Color ink = new Color(15, 23, 42);
            double headW = note.beats >= 4.0 ? 15.0 : 13.0;
            double headH = 9.5;

            // 符頭（微傾斜橢圓）
            AffineTransform oldTx = g2.getTransform();
            g2.translate(cx, cy);
            if (note.beats < 4.0) {
                g2.rotate(Math.toRadians(-18));
            }

            Ellipse2D head = new Ellipse2D.Double(-headW / 2.0, -headH / 2.0, headW, headH);
            if (note.filled) {
                g2.setColor(ink);
                g2.fill(head);
            } else {
                // 空心符頭先填白遮住五線譜線，再畫邊框
                g2.setColor(Color.WHITE);
                g2.fill(head);
                g2.setColor(ink);
                g2.setStroke(new BasicStroke(note.beats >= 4.0 ? 2.4f : 2.0f));
                g2.draw(head);
            }
            g2.setTransform(oldTx);

            // 附點
            if (note.dotted) {
                g2.setColor(ink);
                g2.fill(new Ellipse2D.Double(cx + 10.5, cy - 5.5, 4.4, 4.4));
            }

            // 符幹
            if (note.hasStem) {
                double stemX = cx + 5.6;
                double stemBottomY = cy - 1.0;
                double stemTopY = cy - 33.0;
                g2.setColor(ink);
                g2.setStroke(new BasicStroke(1.8f, BasicStroke.CAP_ROUND, BasicStroke.JOIN_ROUND));
                g2.draw(new Line2D.Double(stemX, stemBottomY, stemX, stemTopY));

                // 符尾（八分 1 條，十六分 2 條）
                for (int f = 0; f < note.flagCount; f++) {
                    double fy = stemTopY + f * 7.5;
                    CubicCurve2D flag = new CubicCurve2D.Double(
                        stemX, fy,
                        stemX + 10.0, fy + 2.0,
                        stemX + 11.5, fy + 10.0,
                        stemX + 5.5, fy + 16.5
                    );
                    g2.setStroke(new BasicStroke(2.2f, BasicStroke.CAP_ROUND, BasicStroke.JOIN_ROUND));
                    g2.draw(flag);
                }
            }
        }

        private String formatBeat(double beats) {
            if (Math.abs(beats - Math.rint(beats)) < 1e-6) {
                return String.valueOf((int) Math.rint(beats));
            }
            return String.valueOf(beats);
        }
    }

    /**
     * 產生無須外部音檔的節拍器點擊聲 (16-bit mono PCM)
     */
    private static byte[] synthesizeClick(double freqHz, double durationSec, double volume) {
        int numSamples = (int) (SAMPLE_RATE * durationSec);
        byte[] buffer = new byte[numSamples * 2];

        for (int i = 0; i < numSamples; i++) {
            double t = (double) i / SAMPLE_RATE;
            double envelope = Math.exp(-t * 48.0);
            double sample = Math.sin(2.0 * Math.PI * freqHz * t) * envelope * volume;
            short pcm = (short) Math.max(Short.MIN_VALUE, Math.min(Short.MAX_VALUE, sample * Short.MAX_VALUE));
            buffer[2 * i] = (byte) (pcm & 0xFF);
            buffer[2 * i + 1] = (byte) ((pcm >> 8) & 0xFF);
        }
        return buffer;
    }

    private static void playPcmAsync(byte[] pcmData) {
        Thread audioThread = new Thread(() -> {
            AudioFormat format = new AudioFormat(SAMPLE_RATE, 16, 1, true, false);
            try (SourceDataLine line = AudioSystem.getSourceDataLine(format)) {
                line.open(format, pcmData.length);
                line.start();
                line.write(pcmData, 0, pcmData.length);
                line.drain();
            } catch (LineUnavailableException | IllegalArgumentException ex) {
                // 若環境無音效裝置，仍維持視覺燈號與節拍辨識運作
            }
        }, "ClickAudio-Thread");
        audioThread.setDaemon(true);
        audioThread.start();
    }

    public static void main(String[] args) {
        SwingUtilities.invokeLater(() -> {
            RhythmTranscriber app = new RhythmTranscriber();
            app.setVisible(true);
        });
    }
}
