/**
 * /learn — Learning hub for Spock:
 * The Little Checker (/book), interactive Playground (/try), agent onboarding (/install.md),
 * and deep language comparisons (/compare/tla, /compare/quint, /compare/lemmascript).
 */
import { esc } from './html.ts';
import { INSTALL_GUIDE_PATH } from './onboarding.ts';
import { EXAMPLES_VERSION } from './preview.ts';
import { pageHero, pageShell, sectionBand } from './ui.ts';

const BOOK_HIGHLIGHTS = [
  { href: '/book/1-lamps-and-boxes', num: '01', title: 'Lamps and Boxes', sub: 'State, actions, and invariants' },
  { href: '/book/5-waiting-for-pancakes', num: '05', title: 'Waiting for Pancakes', sub: 'Liveness and fairness' },
  { href: '/book/6-climbing-past-infinity', num: '06', title: 'Climbing Past Infinity', sub: 'Unbounded proofs for any N' },
  { href: '/book/8-when-the-rubber-meets-the-spec', num: '08', title: 'When the Rubber Meets the Spec', sub: 'Trace conformance & MBT' },
  { href: '/book/9-paths-and-deadlines', num: '09', title: 'Paths and Deadlines', sub: 'CTL branching & within(k)' },
  { href: '/book/11-chance-and-schedulers', num: '11', title: 'Chance and Schedulers', sub: 'Qualitative MDP probability' },
] as const;

export function learnPage(): string {
  const chapters = BOOK_HIGHLIGHTS.map(
    (c) => `<a class="learn-ch" href="${c.href}">
      <span class="learn-ch-num">${c.num}</span>
      <span>
        <strong>${esc(c.title)}</strong>
        <small>${esc(c.sub)}</small>
      </span>
    </a>`,
  ).join('\n');

  return pageShell({
    active: 'learn',
    title: 'Learn — spock',
    ogUrl: 'https://spock.leostera.dev/learn',
    description:
      'Learn Spock: read The Little Checker (12 Socratic chapters), try the browser playground, onboard your coding agent, and compare Spock with TLA+, Quint, and LemmaScript.',
    body: [
      pageHero({
        id: 'learn-title',
        title: 'Learn Spock',
        ledeHtml:
          'Start from first principles with <em>The Little Checker</em>, experiment live in the browser, or read how Spock compares to TLA+, Quint, and LemmaScript.',
      }),
      sectionBand({
        labelledBy: 'book-section',
        content: `<div class="learn-book-hero">
        <div class="learn-book-copy">
          <span class="cmp-index-kicker">Interactive Book · 12 Chapters</span>
          <h2 id="book-section">The Little Checker</h2>
          <p>
            A Socratic Q&amp;A introduction to formal modeling in the spirit of <em>The Little Schemer</em>. Every spec in all 12 chapters is checked live against <code>spock v${EXAMPLES_VERSION}</code> in CI — from basic state machines and liveness to unbounded <code>any N</code> proofs, branching time, probability, and trace conformance.
          </p>
          <div class="learn-actions">
            <a class="btn-primary" href="/book">Read the book →</a>
            <a class="btn-ghost" href="/try">Open playground</a>
            <a class="btn-ghost" href="${INSTALL_GUIDE_PATH}">Agent guide (install.md)</a>
          </div>
        </div>
        <div class="learn-chapters" aria-label="Selected chapters">
          ${chapters}
        </div>
      </div>`,
      }),
      sectionBand({
        labelledBy: 'compare-section',
        tinted: true,
        content: `<div class="subpage-sec-head">
        <h2 id="compare-section">Coming from another tool?</h2>
        <p>Honest, side-by-side comparisons covering language design, verification engines, logics, and when to choose each tool.</p>
      </div>
      <div class="cmp-card-grid">
        <a class="cmp-index-card" href="/compare/tla">
          <span class="cmp-index-kicker">Language &amp; Ecosystem</span>
          <h2>Spock vs TLA+</h2>
          <p>Covers TLA+ modeling and every checker in its ecosystem — <strong>TLC</strong>, <strong>warpspec</strong>, <strong>everystate</strong>, <strong>tla-ts</strong>, and <strong>TLAPS</strong>: static types vs <code>TypeOK</code>, <code>UNCHANGED</code> footguns, logics, and measured speed.</p>
          <span class="cmp-index-cta">Read comparison →</span>
        </a>

        <a class="cmp-index-card" href="/compare/quint">
          <span class="cmp-index-kicker">Typed TLA-Family</span>
          <h2>Spock vs Quint</h2>
          <p>Two statically typed successors to TLA+: syntax, Rust/Apalache/TLC execution vs native CPU JIT + Metal/CUDA GPU, unbounded inductive proofs, extra temporal logics, and MBT workflows.</p>
          <span class="cmp-index-cta">Read comparison →</span>
        </a>

        <a class="cmp-index-card" href="/compare/lemmascript">
          <span class="cmp-index-kicker">Protocol vs Code Proofs</span>
          <h2>Spock vs LemmaScript</h2>
          <p>Protocol-level temporal model checking and trace conformance vs TypeScript-level deductive proofs via Dafny and Lean 4 — how they differ and how they compose.</p>
          <span class="cmp-index-cta">Read comparison →</span>
        </a>
      </div>`,
      }),
    ].join('\n\n'),
  });
}
