require("node:fs").mkdirSync("test-output", { recursive: true });
const { chromium } = require("playwright"),
  assert = require("assert");
(async () => {
  let b = await chromium.launch({ channel: "chrome" });
  try {
    const p = await b.newPage();
    p.setDefaultTimeout(5500);
    const errors = [];
    p.on("pageerror", (e) => errors.push(String(e)));
    await p.goto(
      require("node:url").pathToFileURL(process.cwd()).href +
        "/interface-en.html",
    );
    for (let width of [1220, 360]) {
      await p.setViewportSize({ width, height: 980 });
      await p.goto(
        require("node:url").pathToFileURL(process.cwd()).href +
          "/interface-en.html#keeping",
      );
      await p.reload();
      assert.equal(await p.locator("#keeping .redline").count(), 2);
      assert.equal(await p.locator("#keepGraph polyline").count(), 10);
      assert.equal(await p.locator("#keepIndex").innerText(), "7 of 12");
      assert((await p.innerText("#keepGuarantee")).includes("above 1/4"));
      const snap = async (name) =>
        p
          .locator("#keepBoard")
          .screenshot({
            style: "#fiBar{visibility:hidden!important}",
            path: "test-output/en-" + name + width + ".png",
          });
      await snap("keep");
      await p.click("#keepOff");
      assert(await p.isDisabled("#keepGain"));
      assert((await p.innerText("#keepHistory")).includes("at step 3"));
      await p.click("#keepEdge");
      assert.equal(await p.innerText("#keepMargin"), "1/4096");
      assert.equal(await p.innerText("#keepState"), "Markers separated");
      assert.equal(await p.locator("#keepSlice .k-zoom").count(), 1);
      await snap("edge");
      await p.click("#keepBit");
      await p.click("#keepStart");
      await p.click("#keepNext");
      assert.equal(await p.innerText("#keepMargin"), "0");
      assert.equal(await p.innerText("#keepState"), "Touching a marker");
      await p.click("#keepBreak");
      assert.equal(await p.innerText("#keepMargin"), "0.4375");
      assert((await p.innerText("#keepHistory")).includes("at step 2"));
      assert.equal(await p.innerText("#keepState"), "Separation restored");
      const intervals = await p
        .locator("#keepGraph .k-loss")
        .evaluateAll((nodes) =>
          nodes.map((el) => [+el.dataset.lo, +el.dataset.hi]),
        );
      assert(
        Math.abs(intervals[0][0] - 5 / 3) < 1e-12 &&
          Math.abs(intervals[1][1] - 20 / 9) < 1e-12,
      );
      assert.equal(await p.locator("#keepSlice .k-zoom").count(), 0);
      await snap("recovered");
      await p.press("#keepTime", "ArrowLeft");
      assert.equal(await p.innerText("#keepMargin"), "−0.125");
      assert.equal(await p.innerText("#keepState"), "Separation lost");
      await snap("lost");
      await p.click("#keepSafe");
      await p.press("#keepGain", "ArrowRight");
      assert((await p.innerText("#keepGuarantee")).includes("above 1/2"));
      await p.press("#keepSpeed", "End");
      assert(
        (await p.innerText("#keepGuarantee")).includes(
          "There is no general guarantee",
        ),
      );
      await p.press("#keepSpeed", "Home");
      assert.equal(await p.innerText("#keepMargin"), "1");
      await p.click("#keepStart");
      await p.click("#keepPlay");
      await p.waitForFunction(
        () => Number(document.getElementById("keepTime").value) > 0,
      );
      await p.click("#keepPlay");
      assert.equal(await p.innerText("#keepPlay"), "Play");
      await p.click("#keepSafe");
      await p.click('#keeping a[href="#th-recovery_interval"]');
      await p
        .locator("#th-recovery_interval pre")
        .first()
        .waitFor({ state: "visible" });
      await p.click('#keepLimit a[href="#th-exact_drift_threshold"]');
      await p
        .locator("#th-exact_drift_threshold pre")
        .first()
        .waitFor({ state: "visible" });
      await p.click('#keepLimit a[href="#th-direction_threshold"]');
      await p
        .locator("#th-direction_threshold pre")
        .first()
        .waitFor({ state: "visible" });
      await p.click('#bounds a[href="#keepBoard"]');
      assert.deepEqual(errors, []);
      if (width === 1220) {
        const matrix = await p.evaluate(() => {
          const el = (n) => document.getElementById("keep" + n);
          const choose = (n, v) => {
            el(n).value = v;
            el(n).dispatchEvent(new Event("input", { bubbles: true }));
          };
          const pats = {
            Safe: [1, 1, 1, 0.5, -0.5, -1, -1, -1, -1, -1, 0, 1],
            Edge: Array(12).fill(1),
            Break: [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
          };
          let count = 0,
            frames = 0;
          for (const [preset, series] of Object.entries(pats)) {
            for (const k of [0.25, 0.5, 0.75, "Bit", "Off"]) {
              for (let d = 0; d <= 8; d++) {
                el(preset).click();
                const D = d / 8;
                choose("Speed", D);
                if (typeof k === "number") choose("Gain", k);
                else el(k).click();
                let error = 0;
                for (let n = 0; n < 13; n++) {
                  choose("Time", n);
                  const reserve = 1 - Math.abs(error);
                  const state = el("State").textContent,
                    sign =
                      state === "Touching a marker"
                        ? 0
                        : state === "Separation lost"
                          ? -1
                          : 1;
                  if (Math.sign(reserve) !== sign)
                    throw Error([preset, k, D, n, reserve, state].join(" "));
                  const display = el("Margin")
                    .textContent.replace("≈ ", "")
                    .replace(",", ".")
                    .replace("−", "-");
                  const val = display.includes("/")
                    ? Number(display.split("/")[0]) /
                      Number(display.split("/")[1])
                    : Number(display);
                  if (
                    !Number.isFinite(val) ||
                    Math.abs(val - reserve) > 0.000051
                  )
                    throw Error([display, n, reserve].join(" "));
                  if (typeof k === "number" && D <= k && reserve <= 0)
                    throw Error("Нарушение порога");
                  if (
                    typeof k === "number" &&
                    D < k &&
                    reserve < 1 - D / k - 1e-10
                  )
                    throw Error("Нарушение запаса");
                  error =
                    (typeof k === "number"
                      ? (1 - k) * error
                      : error + (k === "Off" ? 0 : error < 0 ? 0.5 : -0.5)) -
                    D * (series[n] || 0);
                  frames++;
                }
                count++;
              }
            }
          }
          el("Safe").click();
          return [count, frames];
        });
        console.log("Runs and cross sections", matrix);
        assert.deepEqual(matrix, [135, 1755]);
      }
      console.log(
        "Separation, thresholds, margin, loss, recovery and Lean links",
        width,
      );

      await p.goto(
        require("node:url").pathToFileURL(process.cwd()).href +
          "/interface-en.html#foam",
      );
      await p.reload();
      assert.equal(await p.locator("#foam .redline").count(), 2);
      assert.equal(await p.locator("#selfFoam .redline").count(), 1);
      assert.equal(await p.locator(".redline").count(), 21);
      assert.equal(await p.locator(".family").count(), 21);
      assert.equal(await p.locator("#foamFrame").innerText(), "Step 3 of 12");
      await p
        .locator("#foamDemo")
        .screenshot({
          style: "#fiBar{visibility:hidden!important}",
          path: "test-output/en-foam" + width + ".png",
        });
      await p.click("#foamLog");
      assert(await p.locator("#foamJournal").isVisible());
      assert.equal(await p.innerText("#radA .present"), "1");
      assert.equal(await p.innerText("#radB .present"), "2");
      await p
        .locator("#foamDemo")
        .screenshot({
          style: "#fiBar{visibility:hidden!important}",
          path: "test-output/en-journal" + width + ".png",
        });
      for (let i = 0; i < 12; i++) {
        let t = await p.evaluate(() =>
          ["traceA", "traceB", "radA", "radB"].map(
            (id) =>
              document.getElementById(id).querySelector(".present").textContent,
          ),
        );
        assert.deepEqual(t, [t[0], t[0], "1", t[0] === "1" ? "2" : "1"]);
        let v = await p.innerText("#valuesA"),
          v2 = await p.innerText("#valuesB");
        assert(
          v.includes("d = " + (t[0] === "1" ? 1 : 2)) && v2.includes("d = 2"),
        );
        await p.click("#foamNext");
      }
      await p.click("#foamLog");
      await p.press("#foamStep", "Home");
      assert.equal(await p.innerText("#foamFrame"), "Step 1 of 12");
      await p.click("#foamRun");
      await p.waitForFunction(
        () =>
          document.getElementById("foamFrame").textContent !== "Step 1 of 12",
      );
      await p.click("#foamRun");
      assert.equal(await p.innerText("#foamRun"), "Play");
      await p.click('#foam a[href="#th-identical_sensor_streams"]');
      await p
        .locator("#th-identical_sensor_streams pre")
        .first()
        .waitFor({ state: "visible" });
      await p.click('.route a[href="#selfFoam"]');
      await p.click("#guardMove");
      assert.equal(await p.locator("#guardCurrent").textContent(), "21043…");
      await p.selectOption("#guardChoice", "21030");
      await p.click("#guardMove");
      assert.equal(await p.locator("#guardCurrent").textContent(), "21043…");
      assert((await p.innerText("#guardRead")).includes("Rejected"));
      await p
        .locator("#guardDemo")
        .screenshot({
          style: "#fiBar{visibility:hidden!important}",
          path: "test-output/en-guard" + width + ".png",
        });
      await p.press("#guardDepth", "ArrowLeft");
      assert.equal(await p.locator("#guardCurrent").textContent(), "21044…");
      await p.click("#guardMove");
      assert.equal(await p.locator("#guardCurrent").textContent(), "21030…");
      await p.click("#guardReset");
      assert.equal(await p.locator("#guardCurrent").textContent(), "21044…");
      assert.equal(await p.locator("#memoryGrid div").count(), 12);
      assert.equal(await p.locator("#memoryGrid .differ").count(), 0);
      await p.click("#andRadius");
      assert.equal(await p.locator("#memoryGrid .differ").count(), 11);
      assert((await p.innerText("#memorySummary")).includes("at step 2"));
      await p
        .locator("#memoryRun")
        .screenshot({
          style: "#fiBar{visibility:hidden!important}",
          path: "test-output/en-memory" + width + ".png",
        });
      await p.press("#guardDepth", "End");
      assert.equal(await p.locator("#memoryGrid .differ").count(), 0);
      assert((await p.innerText("#memorySummary")).includes("rejected every"));
      await p.press("#guardDepth", "Home");
      assert.equal(await p.locator("#memoryGrid .differ").count(), 6);
      await p.click("#guardReset");
      assert.equal(await p.locator("#memoryGrid .differ").count(), 0);
      assert.equal(await p.getAttribute("#bitOnly", "aria-pressed"), "true");
      await p.click('#memoryRun a[href="#th-sensor_guard_continuity"]');
      await p
        .locator("#th-sensor_guard_continuity pre")
        .first()
        .waitFor({ state: "visible" });
      await p.click('#selfFoam a[href="#th-readable_iff_empty_frontier"]');
      await p
        .locator("#th-readable_iff_empty_frontier pre")
        .first()
        .waitFor({ state: "visible" });
      console.log(
        "Foam, sensors, log, controller decisions and links to proofs checked",
        width,
      );

      await p.goto(
        require("node:url").pathToFileURL(process.cwd()).href +
          "/interface-en.html#two",
      );
      assert.equal(await p.locator("#two .redline").count(), 3);
      assert(
        (await p.innerText("#central-question")).includes(
          "boundary between the first nothing and the second nothing?",
        ),
      );
      await p.click("#swapTag");
      assert((await p.innerText("#slotSay")).includes("right"));
      await p.click("#hideTag");
      assert(await p.isDisabled("#swapTag"));
      await p.click("#hideTag");
      await p.click("#swapTag");
      await p.press("#binaryDepth", "Home");
      for (let i = 1; i <= 5; i++) {
        assert.equal(
          await p.locator("#binTree circle").count(),
          2 ** (i + 1) - 1,
        );
        const q = await p.innerText("#binRelative");
        await p.click("#flipBit");
        assert.equal(q, await p.innerText("#binRelative"));
        if (i < 5) await p.press("#binaryDepth", "ArrowRight");
      }
      await p.click("#adj");
      assert((await p.innerText("#edgeCase")).includes("0111"));
      await p.click("#opp");
      await p.press("#binaryDepth", "ArrowLeft");
      await p.press("#binaryDepth", "ArrowLeft");
      await p
        .locator("#slotDemo")
        .screenshot({
          style: "#fiBar{visibility:hidden!important}",
          path: "test-output/en-slots" + width + ".png",
        });
      await p
        .locator("#binaryForm .duo")
        .screenshot({
          style: "#fiBar{visibility:hidden!important}",
          path: "test-output/en-trees" + width + ".png",
        });
      await p.click('#two a[href="#th-same_relative_record"]');
      await p
        .locator("#th-same_relative_record pre")
        .first()
        .waitFor({ state: "visible" });
      await p.click('.route a[href="#chertogi"]');
      for (const key of ["mp", "er", "wdr", "tmi", "ig", "bs"]) {
        await p.click('.fi-wheel a[href="#fi-' + key + '"]');
        assert(await p.locator("#fi-" + key + " .redline").isVisible());
        assert.equal(await p.locator(".fi-text article:visible").count(), 1);
      }
      await p
        .locator(".fi-layout")
        .screenshot({
          style: "#fiBar{visibility:hidden!important}",
          path: "test-output/en-links" + width + ".png",
        });
      await p.click("#fi-bs .refs a:last-child");
      await p
        .locator("#th-incidence_frontier pre")
        .first()
        .waitFor({ state: "visible" });
      await p.click('.route a[href="#fractalStudy"]');
      await p.press("#windowDepth", "Home");
      assert((await p.innerText("#rayA")).includes("4444"));
      await p.press("#windowDepth", "End");
      assert(
        (await p.innerText("#shrink"))
          .replace(/[\s,]/g, "")
          .includes("9765625"),
      );
      await p.press("#windowDepth", "Home");
      for (let i = 0; i < 4; i++) await p.press("#windowDepth", "ArrowRight");
      await p
        .locator("#scope")
        .screenshot({
          style: "#fiBar{visibility:hidden!important}",
          path: "test-output/en-scope" + width + ".png",
        });
      await p.click('#fractalStudy a[href="#th-incidence_frontier"]');
      await p
        .locator("#th-incidence_frontier pre")
        .first()
        .waitFor({ state: "visible" });
      await p.click('#motion a[href="#th-tenth_level"]');
      await p
        .locator("#th-tenth_level pre")
        .first()
        .waitFor({ state: "visible" });
      await p.press("#seek", "End");
      assert(
        (await p.innerText("#stats")).replace(/[\s,]/g, "").includes("9765625"),
      );
      await p.click("#map button:last-child");
      assert((await p.innerText("#title")).includes("crossing"));
      const r = await p.evaluate(() => [
        document.body.scrollWidth,
        document.querySelectorAll('[id^="th-"]').length,
        [...document.querySelectorAll('a[href^="#"]')]
          .filter((a) => !document.getElementById(a.hash.slice(1)))
          .map((a) => a.hash),
        document.querySelectorAll(".redline").length,
      ]);
      console.log(width, r, errors);
      assert.deepEqual(r.slice(0, 3), [width, 152, []]);
      assert(!errors.length);
    }
  } finally {
    await b.close();
  }
})();
