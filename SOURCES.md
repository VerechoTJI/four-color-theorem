# 來源、採用範圍與修訂

## 工具鏈

專案使用 [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1) 及 [Mathlib d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)。[lean-toolchain](lean-toolchain) 指定 Lean 版本，[lake-manifest.json](lake-manifest.json) 記錄套件版本。選用這組版本是為了與 OpenAI 的兩個數學模組共用同一個 Lean 環境。

## ATG 與 SAC

[OpenAI math](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean) 的原始碼位於 [vendor/openai-math](vendor/openai-math)，保留 [Apache 2.0 授權](vendor/openai-math/LICENSE)。本專案引用 42 個 Lean 檔案，均與該版本的檔案逐位元組相同。

- [Arithmetic tensor geometry](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/382.md) 提供 [Tensor.Layout](vendor/openai-math/OAI/NumberTheory/Transcendence/Tensor/Layout.lean) 中的位置、局部性、拼接和張量限制。[Layout.Restrictions](vendor/openai-math/OAI/NumberTheory/Transcendence/Tensor/Layout/Restrictions.lean) 的 `sum_factor` 將所有面配色的求和分解成每個面各自求和後的乘積。專案用它計算固定邊端配色的相容面配色數。
- [Synthetic arithmetic cohomology](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md) 提供 [SAC.Poles](vendor/openai-math/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/SAC/Poles.lean) 的時間區間、質量和 `Pin`，以及 [SAC.Pole](vendor/openai-math/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/SAC/Pole.lean) 和 [P2.PolesWidth](vendor/openai-math/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/PolesWidth.lean) 的積分與單調性。`sacWidth` 採用 [SAC.Weights](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/SAC/Weights.lean#L124-L130) 中 `width` 欄位的合成公式。這裡用到的部分止於寬度理論，無須假設算術黎曼–羅赫定理或其他數論猜想。

## 四色定理與組合資料

平面圖轉成區域的幾何構造，取自 [DunpengCai/FourColorStudy](https://github.com/DunpengCai/FourColorStudy/tree/aef0979891997ebd3be6a6b8de81eba5ae83a4e5)。[五個原始檔](vendor/fourcolor-study/FourColorStudy) 保留該版本內容，詳見 [LICENSE](vendor/fourcolor-study/LICENSE) 和 [NOTICE](vendor/fourcolor-study/NOTICE)。

離散化、有限組合地圖、可約性、放電規則和案例樹，取自該專案收錄的 [FourColorTheorem-Lean4](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4/tree/20fa34599f5189dd569d96dd22f306c94ab1c446)。依[上游聲明](vendor/fourcolor-study/upstream/NOTICE)，此移植工作由 Robert D. Barish 指導，使用 Claude Opus 5.5，沿用 Georges Gonthier 等人的 [Coq/Rocq 形式化](https://github.com/coq-community/fourcolor)。633 個構形和放電規則源自 Neil Robertson、Daniel P. Sanders、Paul D. Seymour 及 Robin Thomas 的論文 [The four-colour theorem](https://doi.org/10.1006/jctb.1997.1750)，J. Combin. Theory Ser. B 70 (1997), 2–44。上游的 [Apache 2.0 授權](vendor/fourcolor-study/upstream/LICENSE) 及 [CeCILL-B 原文](vendor/fourcolor-study/upstream/LICENSES/CeCILL-B.txt) 隨附保留。

本專案使用既有的電腦輔助證明與構形資料。ATG 和 SAC 負責其中的著色拼接、計數及放電總量推論。對研究成果的歸屬，應將本專案描述為既有證明的一種改寫。構形清單、幾何離散化與完整的可約性檢查均有上列來源。

### 對上游檔案的修訂

[upstream/FourColor](vendor/fourcolor-study/upstream/FourColor) 共 803 份 Lean 原始碼。以下列出四份有修改的檔案及一份節錄檔。其他檔案均與 FourColorStudy 收錄的版本相同。

| 檔案 | 本專案的修訂 |
| --- | --- |
| [Patch.lean](vendor/fourcolor-study/upstream/FourColor/Patch.lean) | 在 `Hypermap.Patch.colorable_patch` 中，使用專案的 `ATG.amalgamate` 合併相容的兩份著色。 |
| [Fast/Part.lean](vendor/fourcolor-study/upstream/FourColor/Fast/Part.lean) | 原始版本使用 Lean 4.35.0-rc2。改以布林值等價式證明 `memRangeFast_eq`，並證明 `Nat.beq` 與 `==` 的結果相同。 |
| [Fast/Hubcap.lean](vendor/fourcolor-study/upstream/FourColor/Fast/Hubcap.lean) | 在四處計算等價的證明中使用上述自然數比較引理。 |
| [Fast/RedPart.lean](vendor/fourcolor-study/upstream/FourColor/Fast/RedPart.lean) | 在 `redpartFast_eq` 使用上述比較引理。 |
| [ChargeBound.lean](vendor/fourcolor-study/upstream/FourColor/ChargeBound.lean) | 從上游 `Unavoidability.lean` 節錄單邊分數的局部上界，將匯入範圍縮至 `Present.Basic`。 |

完整的構形檢查仍使用上游的演算法和資料，包含 [633 份個別證明](vendor/fourcolor-study/upstream/FourColor/Reducibility) 和 [5 至 11 邊的案例樹](vendor/fourcolor-study/upstream/FourColor/Present)。[Engine/Gen.lean](vendor/fourcolor-study/upstream/FourColor/Engine/Gen.lean) 在產生證書時會執行元程式。生成的中間資料須滿足 Lean 核心檢查的等式。[Verify.lean](Verify.lean) 可從空環境重新檢查證明項，這一步會讀取已產生的常數，無須再次執行證書產生器。

專案未匯入上游的 `Unavoidability`、`Combinatorial4ct`、`FourColorThm` 或 `Solution`。本地程式從個別檢查、單邊上界與幾何引理建立歸納證明。重新檢查時會追蹤最終定理的依賴關係，也會確認沒有沿用 `posz_dscore` 或 `dscore_roots` 的全圖正分推論。

## 外部檢查器

[scripts/crosscheck.py](scripts/crosscheck.py) 先匯出指定的定理和遞迴依賴，核對檔案中的定理名稱和公理清單，再把同一份 NDJSON 送交 nanoda 及 con-ron。兩者分別實作 Lean 證明項的檢查。腳本會核對檔案在兩次檢查前後的 SHA-256，並要求兩個程式都正常結束。這個雜湊值用於辨識一次執行中的匯出檔。定理在工作區重新編譯後，輸出次序等細節可能改變。

- 匯出程式採用 [leanprover/lean4export 的 cacf989b](https://github.com/leanprover/lean4export/tree/cacf989bd75f608700820f6afc595f32e7a99a4d) 版本。它的標籤是 `v4.34.0-rc2`。建置時指定本專案的 `leanprover/lean4:v4.34.1`，讓匯出程式能讀取專案的編譯檔。
- 兩個獨立執行檔來自 [Lean 4.35.0-rc2 Linux x86-64 官方發行版](https://github.com/leanprover/lean4/releases/tag/v4.35.0-rc2)。這兩個程式讀取 NDJSON，專案編譯器維持 4.34.1。檢查時 con-ron 使用 `--verified`，nanoda 使用 `unpermitted_axiom_hard_error: true`。
- 額外匯出的基礎常數清單參照[上游檢查腳本](https://github.com/DunpengCai/FourColorStudy/blob/aef0979891997ebd3be6a6b8de81eba5ae83a4e5/upstream/fourcolor/scripts/palomar_check.sh)。其中明確包含三個標準公理，方便外部核心驗證原始常數。實際證明需要的公理由 `Verify.lean` 從最終定理往回追蹤，並由 `CheckProofs.lean` 分別列出。
- 專案壓縮檔提供原始碼及驗證紀錄。第三方檢查器可依下列步驟另外安裝。執行前先完成 README 所列的建置。在 Linux x86-64 上可由專案根目錄執行下列指令。腳本需要 Python 3.11 以上，解壓縮需要支援 zstd 的 tar。

```sh
set -eu
tools_dir="$PWD/.lake/proof-tools"
mkdir -p "$tools_dir"
git clone --depth 1 --branch v4.34.0-rc2 https://github.com/leanprover/lean4export.git "$tools_dir/lean4export"
test "$(git -C "$tools_dir/lean4export" rev-parse HEAD)" = cacf989bd75f608700820f6afc595f32e7a99a4d
(
  cd "$tools_dir/lean4export"
  ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1 lake build
)
(
  cd "$tools_dir"
  curl -fL https://github.com/leanprover/lean4/releases/download/v4.35.0-rc2/lean-4.35.0-rc2-linux.tar.zst -o tools.tar.zst
  echo 'b67d0e0ba959fc74e186f1b44aebca32d6ecb6a28f8e9a029fc4e9f73398a049  tools.tar.zst' | sha256sum -c -
  tar --zstd -xf tools.tar.zst --strip-components=1 lean-4.35.0-rc2-linux/bin/nanoda_bin lean-4.35.0-rc2-linux/bin/con-ron
)
export PATH="$tools_dir/bin:$tools_dir/lean4export/.lake/build/bin:$PATH"
python3 scripts/crosscheck.py counts --jobs 1
python3 scripts/crosscheck.py links --jobs 1
python3 scripts/crosscheck.py framework --jobs 1
python3 scripts/crosscheck.py main --jobs 3
```

`counts` 檢查正二十面體的 240 種配色。`links` 檢查 18 個連結圖論、ATG、SAC 與有限域的引理。`framework` 檢查以局部證明為前提的歸納、平面地圖推論和有限圖擴展到無限圖的緊緻性步驟。`main` 檢查有限圖、任意大小的圖、實平面地圖、組合地圖及張量正值這五個結論。輸出檔分組放在 `.lake/crosscheck/` 下。若要在同一台機器重新執行，設定 `PATH` 後直接執行最後四行即可。

若檢查中斷而匯出檔仍在，可用 `--reuse-export` 接上上次紀錄中的 SHA-256，重驗那一份檔案。`--only nanoda` 或 `--only con-ron` 可單獨重跑其中一項。更新原始碼或重新建置後，要檢查最新成果時，應重新匯出。

[scripts/sources.py](scripts/sources.py) 核對工具鏈、模組清單、構形編號及各構形使用的邊界長度。若有上列固定版本的 OpenAI math 和 FourColorStudy 本地 Git 工作目錄，可提供 `--math` 與 `--study` 參數，將專案內的檔案與指定提交的 Git 物件逐一比對。來源比對與 Lean 核心驗證的責任各自獨立。
