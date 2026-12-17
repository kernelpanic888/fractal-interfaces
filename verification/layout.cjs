require("node:fs").mkdirSync("test-output", { recursive: true });
const { chromium } = require("playwright"),
  fs = require("fs"),
  assert = require("assert/strict");
const root = require("node:url").pathToFileURL(process.cwd()).href + "/";
(async () => {
  let b = await chromium.launch({ channel: "chrome" });
  try {
    const page = await b.newPage();
    const issues = [],
      errors = [];
    page.on("pageerror", (e) => errors.push(String(e)));
    for (const lang of ["ru", "en"]) {
      const link =
        root + (lang === "ru" ? "interface" : "interface-en") + ".html";
      await page.goto(link + "#bounds");
      for (const width of [
        320, 360, 375, 390, 430, 580, 600, 700, 720, 768, 780, 781, 800, 860,
        900, 901, 960, 1024, 1100, 1220, 1446,
      ]) {
        await page.setViewportSize({ width, height: 890 });
        const data = await page.evaluate(async (width) => {
          await new Promise((r) =>
            requestAnimationFrame(() => requestAnimationFrame(r)),
          );
          const seen = new Set(),
            el = (id) => document.getElementById(id);
          const desc = (e) =>
            [
              e.id,
              e.tagName,
              e.className?.baseVal || e.className,
              e.innerText?.trim().slice(0, 30),
            ].join(" ");
          const all = [...document.querySelectorAll("body *")];
          for (const e of all) {
            if (
              e.closest(
                "script,style,pre,svg,code,[hidden],details:not([open]) > :not(summary)",
              )
            )
              continue;
            let r = e.getBoundingClientRect();
            if (!(r.width && r.height)) continue;
            if (r.left < -2 || r.right > width + 2)
              seen.add("outside " + desc(e));
            if (
              e.clientWidth > 0 &&
              e.scrollWidth > e.clientWidth + 3 &&
              getComputedStyle(e).overflowX === "visible"
            )
              seen.add("text " + desc(e));
          }
          for (const parent of [
            "#map",
            ".fi-wheel",
            ".langpair",
            ".k-playbar",
            "#inside nav",
            "#level nav",
            "#ticks",
          ]) {
            const hits = [
              ...document.querySelectorAll(parent + " button," + parent + " a"),
            ].filter((e) => e.getBoundingClientRect().width);
            for (const [i, l] of hits.entries())
              for (const r of hits.slice(0, i)) {
                let a = l.getBoundingClientRect(),
                  b = r.getBoundingClientRect();
                if (
                  Math.min(a.right, b.right) - Math.max(a.left, b.left) > 3 &&
                  Math.min(a.bottom, b.bottom) - Math.max(a.top, b.top) > 3
                )
                  seen.add("overlap " + desc(l) + " / " + desc(r));
              }
          }
          for (const text of document.querySelectorAll("svg text")) {
            const root = text.ownerSVGElement,
              range = root.getBoundingClientRect(),
              box = text.getBoundingClientRect();
            if (
              box.width > 0 &&
              range.width > 0 &&
              (box.left < range.left - 2 ||
                box.right > range.right + 2 ||
                box.top < range.top - 3 ||
                box.bottom > range.bottom + 3)
            )
              seen.add(
                "svg clip " + root.parentNode.id + " " + text.textContent,
              );
          }
          const noName = [...document.querySelectorAll("input,button,select")]
            .filter(
              (x) =>
                !x.getAttribute("aria-label") &&
                !x.getAttribute("aria-labelledby") &&
                !x.labels?.length &&
                !x.innerText?.trim(),
            )
            .map((x) => x.id);
          if (noName.length) seen.add("unnamed " + noName.join(","));
          if (document.body.scrollWidth > width)
            seen.add("page wider " + document.body.scrollWidth);
          if (el("fiBar").getBoundingClientRect().height > 72)
            seen.add(
              "sticky height " + el("fiBar").getBoundingClientRect().height,
            );
          return [...seen];
        }, width);
        for (const item of data) issues.push([lang, width, item]);
      }
      await page.setViewportSize({ width: 1220, height: 940 });
      await page.goto(link + "#idea");
      await page.reload();
      const lab = await page.evaluate(async () => {
        const results = [];
        const id = (s) => document.getElementById(s);
        const input = (s, n) => {
          let e = id(s);
          e.value = n;
          e.dispatchEvent(new Event("input", { bubbles: true }));
        };
        const expect = (x, ...k) => {
          if (!x) results.push(k);
        };
        const nums = (e) =>
          e.innerText
            .replace(/[,\s\u00a0\u202f]+(?=\d)/g, "")
            .match(/\d+/g)
            ?.map(Number);
        for (let n = 0; n <= 10; n++) {
          input("seek", n);
          const v = 5 ** n;
          const numbers = nums(id("stats"));
          if (n)
            expect(
              numbers?.[0] === v && numbers?.[1] === 2 * (v - 1),
              "counts",
              n,
              id("stats").textContent,
            );
          expect(
            id("ticks").querySelector("[aria-current=true]") ===
              id("ticks").children[n],
            "tick",
            n,
          );
          input("prefix", n);
          expect(
            id("verdict").innerText.includes(n >= 5 ? "≠" : "="),
            "prefix",
            n,
          );
          input("windowDepth", n);
          expect(
            id("shrink").innerText.replace(/[\s,]/g, "").includes(String(v)),
            "scale",
            n,
          );
        }
        for (const [index, [v, e]] of [
          [5, 8],
          [25, 40],
          [25, 48],
          [125, 248],
        ].entries()) {
          document.querySelectorAll("#level button")[index].click();
          expect(
            id("fractal").querySelectorAll("circle").length === v &&
              id("fractal").querySelectorAll("line,path").length === e,
            "rendered edges",
            index,
          );
        }
        for (let n = 1; n <= 5; n++) {
          input("binaryDepth", n);
          expect(
            id("binTree").querySelectorAll("circle").length ===
              2 ** (n + 1) - 1,
            "binary",
            n,
          );
          const r = id("binRelative").textContent;
          id("flipBit").click();
          expect(r === id("binRelative").textContent, "swap", n);
        }
        id("hideTag").click();
        expect(id("swapTag").disabled, "mask");
        id("hideTag").click();
        const measure = () =>
          [...document.querySelectorAll(".fi-text article")].filter(
            (x) => !x.hidden,
          ).length;
        expect(measure() === 1, "card");
        for (const a of document.querySelectorAll(".fi-wheel a")) {
          a.click();
          expect(
            measure() === 1 && id(a.hash.slice(1)).hidden === false,
            "external",
            a.hash,
          );
        }
        for (const scene of ["Safe", "Edge", "Break"])
          for (const rule of ["Exact", "Bit", "Off"]) {
            id("keep" + scene).click();
            id("keep" + rule).click();
            input("keepSpeed", 0);
            expect(
              /both markers stay in place|обе метки остаются на месте/.test(
                id("keepRule").innerText,
              ),
              "D=0",
              scene,
              rule,
            );
            for (let n = 0; n < 13; n++) {
              input("keepTime", n);
              expect(
                Number(id("keepMargin").textContent.replace(",", ".")) ===
                  (rule === "Bit" && n % 2 ? 0.5 : 1),
                "D=0 margin",
                n,
                rule,
              );
            }
          }
        for (let n = 1; n <= 5; n++) {
          input("guardDepth", n);
          for (const mode of ["bitOnly", "andRadius"]) {
            id(mode).click();
            const g = [...id("memoryGrid").children].map((col) =>
              [...col.querySelectorAll("span")].map((e) => e.textContent),
            );
            const rec = [0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0];
            let values = ["21044", "21044"];
            for (let i = 0; i < 12; i++) {
              values = values.map((prev, j) => {
                const a = rec[i]
                  ? mode === "andRadius" && j
                    ? "21040"
                    : "21043"
                  : "21030";
                return a.slice(0, n) === prev.slice(0, n) ? a : prev;
              });
              expect(values.join() === g[i].join(), "memory", n, mode, i);
            }
          }
        }
        const ds = [...document.querySelectorAll("details[id^=th-]")];
        for (const d of ds) {
          history.replaceState(null, "", "#" + d.id);
          window.dispatchEvent(new HashChangeEvent("hashchange"));
          expect(
            d.open &&
              d.closest(".family").open &&
              d.querySelector("pre").offsetHeight > 0,
            "proof",
            d.id,
          );
          d.open = false;
          d.closest(".family").open = false;
        }
        return {
          results,
          proofs: ds.length,
          buttons: document.querySelectorAll("button").length,
        };
      });
      console.log(lang, JSON.stringify(lab));
    }
    const map = {};
    for (const [lng, w, msg] of issues) (map[lng + " " + msg] ??= []).push(w);
    fs.writeFileSync("test-output/layout.json", JSON.stringify(map, null, 1));
    console.log(
      "layout findings",
      Object.keys(map).length,
      JSON.stringify(map).slice(0, 2200),
      "errors",
      errors,
    );
    assert.deepEqual(errors, []);
    assert.deepEqual(issues, []);
  } finally {
    await b.close();
  }
})();
