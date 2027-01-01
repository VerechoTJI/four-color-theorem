# 用 ATG 與 SAC 形式化四色定理

本專案用 Lean 4 和 Mathlib 研究平面圖的四色問題。有限簡單圖若能畫在實平面上，讓不同的邊只在共同端點相遇，就要能替每個頂點選一種顏色，使相鄰頂點異色。可選的顏色是 `Fin 4` 的四個元素，編號為 0、1、2、3。

**完整定理已通過 Lean 4.34.1、nanoda 和 con-ron 驗證。**  [主定理](FourColorTheorem/Theorem.lean)只需要有限性和可平面嵌入的條件。[依賴紀錄](verification/audit.txt)確認實際使用了 ATG 的分解、拼接和 SAC 寬度的嚴格單調性，也包含 633 個可約性證明與 7 組局部排除。這份證明改寫既有的電腦輔助證明，保留了它的構形資料與放電規則。

[六頁圖解](docs/four-colors-explained.pdf)與[文字說明](Guide.md)先用小例子解釋拼接，再推導 120 分與七種邊數。圖解第 5 頁用清單中的第一個構形示範，外圈改一個顏色會怎樣影響內部。

## 先看定理

[Theorem.lean](FourColorTheorem/Theorem.lean) 的有限圖命題寫成

```lean
theorem four_color_theorem {V : Type*} [Finite V] (G : SimpleGraph V)
    (drawing : IsPlaneEmbeddable G) : G.Colorable 4
```

[平面嵌入](vendor/fourcolor-study/FourColorStudy/GraphTarget.lean) 把不同的頂點放在不同的點上。每條邊是一條連續、沒有自交的弧，其內部避開所有頂點。反向的邊沿原弧反向走。圖可以是空圖，也可以有多個連通分量。

| 結果 | 適用範圍 |
| --- | --- |
| `four_color_theorem` | 有限圖的頂點著色，直接透過有限區域模型證明 |
| `four_color_any` | 同樣具有平面嵌入的任意大小圖，透過有限子圖和緊緻性得出 |
| `four_color_map` | [實平面地圖](vendor/fourcolor-study/upstream/FourColor/RealPlane.lean)的開連通區域。兩個不同區域在共同邊界上有一點至多屬於兩個區域的閉包時，兩區相鄰 |
| `four_color_hypermap` | 以置換描述的有限、平面、無橋組合地圖的面著色 |
| `positive_partition` | 上列組合地圖的四著色張量收縮值大於零，底層集合取在 `Type` |

[CheckProofs.lean](CheckProofs.lean) 另以明確的命題檢查結論。它要求存在一個函數 `c : V → Fin 4`，並對任意一條邊 `G.Adj x y` 證明 `c x ≠ c y`。這項檢查也涵蓋無限圖。

## 證明用了什麼

這是對既有電腦輔助證明的改寫。幾何構造、組合地圖理論、633 個可約構形及放電規則來自既有工作。專案取用其中的中間結果和案例資料，自行組合出從平面嵌入到著色的推論。來源、修改處及授權列在 [SOURCES.md](SOURCES.md)。

1. [平面圖的轉換](FourColorTheorem/PlaneTransfer.lean) 把頂點換成平面區域，確保每條邊兩端對應到相鄰區域。有限個頂點只需要有限個區域。再把這個問題轉成有限組合地圖上的面著色。
2. 在每條有向邊的兩側放上色票，形成一對標記。每個面只能看到屬於自己那一側的標記，這些標記要同色。[算術張量幾何（ATG）](FourColorTheorem/Contraction.lean) 描述每個面能看到的資料。[拼接引理](FourColorTheorem/ATGGlue.lean) 用 `Layout.glue` 合併兩塊交界一致的著色，直接用於[地圖拼接](vendor/fourcolor-study/upstream/FourColor/Patch.lean)。
3. [局部計數](FourColorTheorem/LocalCounts.lean) 先固定一套邊端配色。ATG 的 `Layout.sum_factor` 證明，各面可選方案數的乘積等於所有相容的面配色數。若有任何一條邊的兩側同色，這項配色的權重歸零。再用[合成算術上同調（SAC）](FourColorTheorem/ArithmeticWidth.lean) 給每套邊端配色一個質量為 1 的時間區間，記下權重。整個函數的寬度正好是 ATG 的張量收縮值 `Z`，也就是[合法著色總數](FourColorTheorem/Counting.lean)。
4. [歸納](FourColorTheorem/Induction.lean) 要證明至少有一個時間點的權重為正。若有反例，就依有向邊端數量選最小的反例。所有更小且符合條件的地圖都有正權重的時間點。由 SAC 寬度的嚴格單調性和第 3 步的等式，那些較小地圖都有合法配色。可約性檢查藉此排除能以較小地圖處理的構形。
5. 用第二個 SAC 函數記錄分數。這一次，每個質量為 1 的區間對應一個面。對最小反例，每面先得 60 分，每個邊端扣 10 分，再依放電規則轉移分數。[分數轉移](FourColorTheorem/Ledger.lean) 保持總量，[平面歐拉公式](FourColorTheorem/PlaneCharge.lean) 給出總寬度 120。
6. 每個邊端收到的分數至多為 5。因此一個有 `d` 條邊的面至多有 `60 − 5d` 分。[寬度上界](FourColorTheorem/ChargeEstimate.lean) 與[局部排除](FourColorTheorem/Exclusion.lean) 合起來得出，若每個正分面至少有 `k` 條邊，正分面數 `N` 須滿足 `N × (12 − k) ≥ 24`。最小反例的每個面至少有 5 條邊。逐一排除 5 至 11 邊的正分面後，令 `k = 12` 得到 `0 ≥ 24`，排除最小反例。
7. [Certificates.lean](FourColorTheorem/Certificates.lean) 負責把每項有限檢查的實際證明交給歸納步驟。`LocalChecks` 是中間引理的輸入。最終定理的參數只有圖、有限性及平面嵌入。

ATG 與 SAC 共同處理局部資料的拼接與計數，SAC 也用於估計總分。組合上的難點仍由可約性與局部排除處理。這份成果的範圍是形式化這條推導，沒有主張這兩套理論不可替代，或已找到免用構形清單的短證明。

## 其他可檢查的結果

- [分割公式](FourColorTheorem/Separation.lean) 允許兩個子圖沿任意交界相接。對每種交界配色，左右兩塊的延伸數相乘，再全部加總。這個總數同時是整圖的 ATG 張量收縮值和相應 SAC 函數的寬度。若交界是完全圖，還有[完全圖拼接的乘積公式](FourColorTheorem/CliqueSum.lean)。例如[兩個共用一條邊的三角形](FourColorTheorem/Diamond.lean)共有 48 種合法配色，固定交界後有 4 種。
- [第 1 個構形](FourColorTheorem/FirstConfiguration.lean) 根據原始程式 `cf001.cfprog` 的面鄰接關係構造一張圖。這張圖有 6 個外圈點與 4 個內部點。用[交界配色的計數引理](FourColorTheorem/BoundaryCounts.lean)檢查外圈的 732 種配色。能直接延伸的有 384 種，其中一半有一種填法，另一半有兩種填法。其餘 348 種都無法直接延伸。整塊的配色數和 SAC 寬度都是 576。這項計數用來展示外圈條件，可約性另由上游的 `cf001_reducible` 證明。
- [有限域版本](FourColorTheorem/ColorAlgebra.lean) 把每個頂點看成四元素有限域裡的一個變數，每條邊要求 `(xᵤ − xᵥ)³ = 1`。另加 `xᵥ⁴ = xᵥ` 後，[座標環的維度](FourColorTheorem/FinitePoints.lean) 等於合法著色數。該計數定理也支援其他有限域。
- [正二十面體](FourColorTheorem/Counts.lean) 的 12 個頂點沒有一個符合早期的三項[局部換色條件](FourColorTheorem/Ring.lean)。[平面畫法](FourColorTheorem/Drawings.lean) 和枚舉分開驗證。固定一個三角形的配色後有 10 種延伸，放回顏色排列得到 240 種。四頂點完全圖需要四種顏色，共有 24 種配色。
- [找色程式](FourColorTheorem/Solver.lean) 在找到第一個解時停止，最壞情況可能耗費指數時間。[應用](FourColorTheorem/Applications.lean) 中的 `paint` 和 `paint_extending` 接受一份頂點清單和可判定的鄰接關係，平面嵌入用來證明搜尋必能成功。後者還可預先指定一個完全子圖各頂點互異的顏色。
- [早期的換色研究](Research.lean) 保留 Kempe 路徑和 SAC 訊號的判準。[六頂點例子](FourColorTheorem/Example.lean) 顯示，刪去一點後，某種配色可能使所有測試受阻，同一張圖上仍有其他可延伸的配色。

## 驗證紀錄

| 紀錄 | 核對的內容 |
| --- | --- |
| [建置](verification/build.txt)與[來源](verification/sources.txt) | Lake 建置成功。比對固定版本的原始碼，記錄相同檔案與本地修改 |
| [命題與公理](verification/checks.txt) | 核對主命題，逐一列出 106 個定義與定理使用的公理 |
| [完整依賴](verification/audit.txt) | 有限圖定理涉及 106,780 個宣告。合併任意大小的圖、實平面地圖、組合地圖和張量正值等結論後，共 106,902 個宣告 |
| [完整核心重驗](verification/replay.txt) | 從空白 Lean 核心環境開始，重驗全部 106,902 個宣告，核對七組局部排除和 633 個構形，最後確認五個結論的型別 |
| [完整外部驗證](verification/external-main.txt) | nanoda 與 con-ron 先後接受同一份含五個結論的匯出檔。紀錄含檔案的 SHA-256 和兩個檢查器的執行結果 |
| [構形清單](verification/configurations.csv) | 633 筆，邊界長度為 6 至 14。合計 8,270 輪計算，2,588 個檢查點 |
| [第 1 至 3 個構形](verification/cases-001-003.txt)、[5 邊面](verification/arity-5.txt)與[歸納證明](verification/framework.txt) | 分別從空白 Lean 核心環境重驗指定證明和全部依賴 |
| [搜尋](verification/solver.txt)、[幾何與配色資料](verification/examples.json)和[獨立枚舉](verification/examples.txt) | 用整數座標檢查畫法，另以窮舉核對兩個共邊三角形、四點完全圖與正二十面體的配色 |
| [第 1 個構形的圖與配色](verification/first-configuration.json)和[獨立枚舉](verification/first-configuration.txt) | Lean 以固定相鄰兩點的方法計算各種延伸數，另固定一個三角形驗算總數。Python 從頭枚舉所有配色 |
| [外部檢查一](verification/external-counts.txt)、[二](verification/external-links.txt)、[三](verification/external-framework.txt) | nanoda 與 con-ron 分別核對正二十面體計數、18 個引理與帶有局部檢查前提的歸納證明 |

Lean 核心和外部檢查器使用不同的宣告計數方式。Lean 的 106,902 是沿五個定理追溯得到的常數總數。con-ron 在 `--verified` 模式回報接受 105,157 個宣告，部分由歸納型別產生的宣告在檢查時重建。兩邊的驗證都涵蓋上表列出的五個結論。

完整定理的依賴只用到命題外延性 `propext`、選擇公理 `Classical.choice` 和商型別的等價性規則 `Quot.sound`。[依賴檢查程式](Verify.lean)會拒絕額外公理、未完成證明所用的 `sorryAx`，以及依賴中的不安全或部分定義。

## 持續整合

[Lean 工作流程](.github/workflows/lean.yml) 會檢查每個 Pull Request 和推送到 `main` 的提交，也支援手動執行。它依 `lean-toolchain` 和 `lake-manifest.json` 安裝固定版本，從 Mathlib 快取下載專案直接或間接匯入的模組。

首次建置時，先編譯共用模組與九份外圈表格，再讓六個工作使用同一份編譯結果。其中四個工作分攤 633 個構形，另兩個工作處理 5 至 11 邊面的局部排除。快取鍵包含共用檔案的 SHA-256，避免混用不同次編譯的結果。

最後一個工作還原共用模組和六組證明，用 Lake 的 `--no-build` 確認每份證明都可直接使用，再建置主定理與 `Research`，檢查證明依賴、公理、構形紀錄和配色範例。Lean 的警告會讓檢查失敗，包括用 `sorry` 暫代的證明。

本機安裝 Git、Elan 和 Python 3.11 以上版本後，執行 `bash scripts/ci.sh` 即可重現最後一個工作的檢查。缺少的建置結果由 Lake 在本機補齊。從空白核心執行的 `--replay` 與外部檢查器另行執行，指令見下節。

## 重現驗證

需要 Git、Elan 及足夠的磁碟與記憶體。專案固定使用 Lean 4.34.1。第一次建置會依 `lake-manifest.json` 下載並編譯相依套件，建議先以較少的平行工作數測試。以下指令在專案根目錄執行。

```sh
export LEAN_NUM_THREADS=2
lake build
lake build Research
lake env lean CheckProofs.lean
lake env lean CheckSolver.lean
lake env lean --run CheckPaint.lean
lake env lean --run Verify.lean
```

[Verify.lean](Verify.lean) 追蹤證明本體及型別的依賴，確認有限圖定理用到 ATG、SAC、633 個可約性證明及 7 組局部排除。容許的公理為 `propext`、`Classical.choice`、`Quot.sound`。加上 `--replay` 可在空白的 Lean 核心環境重新檢查證明項。這一步會花較長時間。`--framework` 模式只檢查以 `LocalChecks` 為前提的中間定理。

```sh
LEAN_NUM_THREADS=1 lake env lean --run Verify.lean --replay
```

也可以單獨複查指定範圍的構形或一組局部排除。下面第一行檢查第 1 到第 3 個構形，第二行檢查 5 邊面。每次都從空白 Lean 核心開始，自動納入指定定理的全部依賴。這兩種模式只報告所選範圍，完整定理請用上面的指令驗證。

```sh
lake env lean --run Verify.lean --cases 1 3
lake env lean --run Verify.lean --arity 5
```

[外部驗證](scripts/crosscheck.py) 另需 Python 3.11 以上、lean4export、nanoda 和 con-ron，安裝版本及重現方式見 [SOURCES.md](SOURCES.md)。Python 用於整理檔案、核對範例與執行外部檢查器。Lean 專案可獨立建置。

[CheckPaint.lean](CheckPaint.lean) 從幾何畫法取得著色存在的證明，再執行兩種搜尋。輸出包含共用一條邊的三角形、四點完全圖、六頂點換色例子與正二十面體。[examples.py](scripts/examples.py) 以整數座標另算線段相交情形，逐一搜尋合法配色，核對兩種結果。[configurations.py](scripts/configurations.py) 則讀取 Lake 記錄的每份構形檢查資料，核對邊界長度、輪數與檢查點數量。這些數量用於重現計算記錄，證明內容由 Lean 核心檢查。

```sh
lake env lean --run CheckPaint.lean > .lake/examples.json
python3 scripts/examples.py .lake/examples.json
lake env lean --run CheckConfiguration.lean > .lake/first-configuration.json
python3 -B scripts/first_configuration.py .lake/first-configuration.json
python3 scripts/configurations.py --check verification/configurations.csv
```
