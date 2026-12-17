require("node:fs").mkdirSync("test-output", { recursive: true });
const { chromium } = require("playwright"),
  assert = require("assert");
const root = require("node:url").pathToFileURL(process.cwd()).href + "/",
  en = root + "interface-en.html",
  ru = root + "interface.html";
(async () => {
  let b = await chromium.launch({ channel: "chrome" });
  try {
    const p = await b.newPage();
    p.setDefaultTimeout(5800);
    const errors = [];
    p.on("pageerror", (e) => errors.push(String(e)));
    const shot = async (id, name) =>
      p
        .locator(id)
        .screenshot({
          path: "test-output/" + name + ".png",
          style: "#fiBar{visibility:hidden!important}",
        });
    const read = async (s) => p.locator(s).innerText();
    const click = async (s) => {
      if (s !== "#fiRU" && s !== "#fiEN") return p.locator(s).click();
      // Use a pointer on the already-visible sticky switch. Locator.click scrolls the
      // document first because the sticky bar is inside the scroll-padding area.
      const r = await p.locator(s).boundingBox();
      assert(r && r.y >= 0 && r.y < 80);
      await p.mouse.click(r.x + r.width / 2, r.y + r.height / 2);
    };
    const auditEN = async () => {
      const problems = await p.evaluate(() => {
        const issues = [],
          w = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT);
        while (w.nextNode()) {
          const x = w.currentNode;
          if (
            !x.parentElement.closest("script,style") &&
            /[а-яё]/i.test(x.data)
          )
            issues.push([x.parentElement.id, x.data.slice(0, 55)]);
        }
        for (const a of document.querySelectorAll("[aria-label],[title]"))
          for (const k of ["aria-label", "title"])
            if (/[а-яё]/i.test(a.getAttribute(k) || "")) issues.push([k, a.id]);
        for (const x of document.querySelectorAll(
          ".route a,.fi-wheel a,button,select",
        ))
          if (x.clientWidth && x.scrollWidth > x.clientWidth + 3)
            issues.push([x.id, x.innerText, x.clientWidth, x.scrollWidth]);
        return issues;
      });
      assert.deepEqual(problems, []);
      assert.equal(await p.locator("html").getAttribute("lang"), "en");
    };
    for (const width of [1220, 360]) {
      await p.setViewportSize({ width, height: 950 });
      await p.goto(ru + "#keepBoard");
      await p.reload();
      await click("#keepBreak");
      await click("#keepBit");
      await p.press("#keepSpeed", "Home");
      await p.press("#keepSpeed", "ArrowRight");
      await click("#foamNext");
      await click("#foamLog");
      await click("#guardMove");
      await p.selectOption("#guardChoice", "21030");
      await click("#guardMove");
      await click("#andRadius");
      await click("#swapTag");
      await click("#adj");
      await p.press("#binaryDepth", "End");
      await click("#flipBit");
      await p.press("#seek", "End");
      await p.press("#prefix", "End");
      await p.press("#windowDepth", "End");
      await click('.fi-wheel a[href="#fi-wdr"]');
      await p.locator("#map button").nth(6).click();
      await p.locator("#inside button").nth(4).click();
      await p.locator("#level button").nth(2).click();
      await click('#keepLimit a[href="#th-positive_reserve_iff"]');
      await p
        .locator("#th-positive_reserve_iff pre")
        .first()
        .waitFor({ state: "visible" });
      const hashBefore = new URL(p.url()).hash;
      const snap = () =>
        p.evaluate(() =>
          [
            ...document.querySelectorAll(
              "input,select,button[aria-pressed],#proofs details,.fi-text article",
            ),
          ]
            .filter((e) => !e.closest("#fiBar"))
            .map((e) => [
              e.id,
              e.value,
              e.open,
              e.hidden,
              e.getAttribute("aria-pressed"),
            ]),
        );
      const prev = await snap(),
        before = await p.locator("#th-positive_reserve_iff").boundingBox();
      const prooftext = await p
        .locator("#th-positive_reserve_iff pre")
        .first()
        .innerText();
      await click("#fiEN");
      await auditEN();
      assert.equal(new URL(p.url()).hash, hashBefore);
      assert.deepEqual(await snap(), prev);
      const after = await p.locator("#th-positive_reserve_iff").boundingBox();
      assert(Math.abs(before.y - after.y) < 60, [before.y, after.y]);
      assert.equal(
        prooftext,
        await p.locator("#th-positive_reserve_iff pre").first().innerText(),
      );
      assert((await read("#guardRead")).includes("Rejected"));
      assert.equal(await p.locator("#guardCurrent").textContent(), "21043…");
      assert.equal(await read("#foamFrame"), "Step 4 of 12");
      assert((await read("#title")).includes("crossing"));
      assert((await read("#kind")).includes("Model B"));
      assert.equal(await read("#step"), "Level two");
      assert((await read("#shrink")).includes("9,765,625"));
      assert((await read("#edgeCase")).includes("0111"));
      assert.equal(await p.locator("#memoryGrid .differ").count(), 11);
      assert((await read("#keepRule")).includes("Move +½"));
      assert((await read("#slotSay")).includes("right"));
      assert.equal(
        await p.getAttribute("#proofs .tools a:last-child", "href"),
        "Lean-check-en.txt",
      );
      assert.equal(
        await p.getAttribute("#keeping a[download]", "href"),
        "FI-01-distinction-en.gif",
      );
      assert(
        (await p.getAttribute("#fi-wdr small a", "href")).endsWith(
          "/en/#board",
        ),
      );
      await click("#fiRU");
      assert.deepEqual(await snap(), prev);
      assert((await read("#guardRead")).includes("Отклонено"));
      await click("#fiEN");
      await auditEN();
      assert.deepEqual(await snap(), prev);
      await p.reload();
      assert.equal(await p.getAttribute("html", "lang"), "en");
      assert(
        await p.locator("#th-positive_reserve_iff pre").first().isVisible(),
      );
      for (const key of ["mp", "er", "wdr", "tmi", "ig", "bs"]) {
        await click('.fi-wheel a[href="#fi-' + key + '"]');
        assert(await p.locator("#fi-" + key + " .redline").isVisible());
      }
      await p.goto(en);
      await auditEN();
      await p.screenshot({ path: "test-output/head" + width + ".png" });
      const counts = await p.evaluate(() => [
        document.body.scrollWidth,
        document.querySelectorAll('[id^="th-"]').length,
        document.querySelectorAll(".redline").length,
        document.querySelectorAll("details.family").length,
      ]);
      assert.deepEqual(counts, [width, 152, 21, 21]);
      assert.deepEqual(errors, []);
      console.log(
        width,
        "RU→EN→RU→EN, state, deep links, proof text, sensor history and local downloads passed",
        counts,
      );
      if (width === 1220) {
        await shot("main", "map-en");
        await shot("#inside", "topology-en");
        await shot("#level", "level3-en");
        await p.locator("#level button").nth(2).click();
        await shot("#level", "level2-en");
        await p.press("#seek", "End");
        await click("#fit");
        await shot("#motion", "level10-en");
        await click("#dive");
        await shot("#motion", "access-en");
      }
      for (const [selector, n] of [
        ["#map button", 7],
        ["#level button", 4],
        ["#inside button", 6],
      ]) {
        for (let i = 0; i < n; i++) {
          await p.locator(selector).nth(i).click();
          await auditEN();
        }
      }
      await click("#keepEdge");
      await click("#keepBit");
      await click("#keepStart");
      await click("#keepNext");
      await auditEN();
      await click("#keepExact");
      await click("#keepPlay");
      await p.waitForFunction(
        () => document.querySelector("#keepPlay").textContent === "Pause",
      );
      await click("#fiRU");
      assert.equal(await read("#keepPlay"), "Пауза");
      await click("#fiEN");
      assert.equal(await read("#keepPlay"), "Pause");
      await click("#keepPlay");
      await click("#foamRun");
      await click("#fiRU");
      assert.equal(await read("#foamRun"), "Пауза");
      await click("#fiEN");
      assert.equal(await read("#foamRun"), "Pause");
      await click("#foamRun");
      await auditEN();
      assert.deepEqual(errors, []);
      console.log(
        width,
        "All graph nodes, recursive levels, topology models and running animation switches passed",
      );
    }
  } finally {
    await b.close();
  }
})();
