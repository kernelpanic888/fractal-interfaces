# FI-01 · Fractal Interfaces / Фрактальные интерфейсы

**Research draft · Черновик · v1.0.0**  
[Aleksey Salkutsan / Алексей Салкуцан](https://orcid.org/0009-0006-8717-0492) · 18 December 2026

[Read in English](https://chertogi-razuma-research.kernelpanic888.chatgpt.site/readers/fractal-interfaces/en/) · [Читать по-русски](https://chertogi-razuma-research.kernelpanic888.chatgpt.site/readers/fractal-interfaces/) · [Download / Скачать ZIP](https://github.com/kernelpanic888/fractal-interfaces/releases/download/v1.0.0/FI-01-fractal-interfaces-v1.0.0.zip) · [Lean 4](Point.lean)

[DOI · 10.5281/zenodo.25361713](https://doi.org/10.5281/zenodo.25361713) · [All versions / Все версии](https://doi.org/10.5281/zenodo.25361712) · [Zenodo](https://zenodo.org/records/25361713)

![The five-point graph at depth three / Граф из пяти точек на третьем уровне](assets/fractal-interfaces.svg)

> What if reality itself is the boundary between the first nothing and the second nothing?  
> And everything is already inside.

Open [interface-en.html](interface-en.html) after extracting the ZIP. Select a depth, follow a point through its five possible continuations, then try changing what the observer can remember. At depth ten the graph has 9,765,625 vertices. Increasing the depth changes how much of a fixed whole the observer distinguishes.

One choice of adjacency on infinite addresses makes the boundary of the set of addresses with a neighbor equal to the entire space. Fixing a finite prefix gives a set with empty boundary. In a separate feedback experiment, strict separation at every finite step and a uniform positive margin have different thresholds. The [English guide](README-en.txt) explains the assumptions and links each experiment to its proof.

**Scope.** The 148 theorems (including auxiliary lemmas) and four equivalences in Lean concern the stated mathematical models. The identity of reality with a boundary remains a hypothesis. The diagrams of quantum foam and selfhood do not establish physical or cognitive mechanisms.

> А что, если сама реальность является границей между первым ничем и вторым ничем?  
> А внутри всё уже есть.

Распакуйте ZIP и откройте [interface.html](interface.html). Выберите глубину, проследите пять продолжений одной точки и измените объём памяти наблюдателя. На десятом уровне у графа 9 765 625 вершин. Целое в модели задано сразу. Меняется глубина, на которой наблюдатель его различает.

При выбранном правиле соседства граница множества бесконечных адресов, имеющих соседа, совпадает со всем пространством адресов. У множества с заданным конечным началом граница пуста. В отдельном опыте с обратной связью можно сравнить условия строгого разделения на каждом шаге и сохранения общего положительного запаса. [Русское руководство](README.txt) связывает опыты с доказательствами.

**Красная граница.** Lean проверил 148 теорем с учётом вспомогательных лемм и четыре эквивалентности в заданных моделях. Тождество реальности и границы остаётся гипотезой. Схемы квантовой пены и самости не устанавливают физических механизмов или устройства сознания.

## Reproduce the checks / Как повторить проверки

The reader works offline. The initial Lean setup requires Elan, Git and network access.  
Для чтения сеть не нужна. Для первоначальной установки Lean нужны Elan, Git и сеть.

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true Point.lean > lean-replay.log
diff -u verification/lean.log lean-replay.log
```

Lean 4.31.0 · Mathlib `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. The archived run used a locally installed build. Зависимости и кэш в архив не входят. Протоколы [RU](Lean-check.txt) и [EN](Lean-check-en.txt) содержат 152 проверки зависимостей.

The Python check compares the actual proof text, line ranges, dependencies, links and bridge rules in both readers. The C++ check builds levels 0–10 and verifies connectivity, uniqueness of edges and exact contraction.  
Python сверяет тексты доказательств, диапазоны строк, зависимости, ссылки и правила связей в обоих ридерах. C++ строит уровни 0–10 и проверяет связность, уникальность рёбер и точную свёртку.

```sh
python3 -m pip install lxml
python3 verification/verify.py
c++ -O2 -std=c++17 verification/graph.cpp -o graph-check
./graph-check < verification/table.txt > graph-replay.log
diff -u verification/graph.log graph-replay.log
```

Browser tests use Node.js, Playwright and installed Google Chrome. Run from the repository root.  
Тесты для Chrome запускаются из корня проекта. Снимки сохраняются в `test-output/`. [Отчёт](Board-check.txt) · [Report](Board-check-en.txt).

```sh
npm install --no-save playwright@1.62.1
node verification/ru.cjs
node verification/en.cjs
node verification/switch.cjs
node verification/layout.cjs
```

**Citation / Для цитирования**

Salkutsan, A. (2026). *FI-01 · Fractal Interfaces / Фрактальные интерфейсы* (1.0.0). Zenodo. [10.5281/zenodo.25361713](https://doi.org/10.5281/zenodo.25361713)

The [single GitHub ZIP](https://github.com/kernelpanic888/fractal-interfaces/releases/download/v1.0.0/FI-01-fractal-interfaces-v1.0.0.zip) is identical to the 11 joined Zenodo volumes. For immediate reading, download the [compact reader with Lean](https://zenodo.org/records/25361713/files/FI-01-reader-and-Lean.zip?download=1). The separate GIFs, PNGs and cover are in the full package.

Для чтения и проверки Lean достаточно [компактного архива](https://zenodo.org/records/25361713/files/FI-01-reader-and-Lean.zip?download=1). Полный ZIP на GitHub побайтно совпадает с архивом из 11 частей Zenodo. [Инструкция по сборке](https://zenodo.org/records/25361713/files/FI-01-START-HERE.txt?download=1) · [Результаты сверки / Verification](publication.json)

## Provenance / Происхождение

[Research journal / Журнал](JOURNAL.md) · [Original reader package / Исходный пакет](https://github.com/kernelpanic888/chertogi-razuma-research/tree/3aa8c96b7c6b74b900ac59f35f5b720044247045/public/readers/fractal-interfaces) · [Cover / Обложка](assets/FI-01-LinkedIn.png)

Aleksey Salkutsan posed the central question and proposed the hypothesis. Lina, an AI assistant, helped with the Lean formalization, diagrams, translation, editing and verification. The cover was made with OpenAI ImageGen. The SVG banner is generated by `python3 assets/plot_banner.py` from the eight graph rules.

Алексей Салкуцан поставил главный вопрос и предложил гипотезу. Лина, ИИ-ассистент, помогла с формализацией в Lean, чертежами, переводом, редактурой и проверкой. Обложка создана в OpenAI ImageGen. SVG-баннер строится по восьми правилам графа.

© 2026 Aleksey Salkutsan. All rights reserved / Все права защищены.
