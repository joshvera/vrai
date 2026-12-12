/**
 * /benchmarks — One unified Rubric × Engine benchmark matrix (Apple M4 Pro):
 * green = passed with wall time, red = timeout (>2m) / OOM / error, gray = unsupported / no port.
 */
import { esc } from './html.ts';
import { pageHero, pageShell, REPO, sectionBand } from './ui.ts';

type Cell =
  | { readonly kind: 'ok'; readonly secs: number; readonly sub?: string; readonly excludedFromBest?: boolean }
  | { readonly kind: 'err'; readonly label: string }
  | { readonly kind: 'na'; readonly label?: string };

interface MatrixRow {
  readonly rubric: string;
  readonly detail: string;
  readonly scale: string;
  readonly spock: Cell;
  readonly warpspec: Cell;
  readonly tlats: Cell;
  readonly everystate: Cell;
  readonly tlc: Cell;
  readonly quint: Cell;
}

interface MatrixGroup {
  readonly title: string;
  readonly rows: readonly MatrixRow[];
}

const ok = (secs: number, sub?: string, excludedFromBest = false): Cell => ({
  kind: 'ok',
  secs,
  sub,
  excludedFromBest,
});
const err = (label: string): Cell => ({ kind: 'err', label });
const na = (label = 'no port'): Cell => ({ kind: 'na', label });

const GROUPS: readonly MatrixGroup[] = [
  {
    title: 'Multi-checker finite models (Apple M4 Pro · 12 workers · 120 s timeout)',
    rows: [
      {
        rubric: 'TwoPhase',
        detail: '9 RMs',
        scale: '10,340,352',
        spock: ok(0.136),
        warpspec: ok(0.168),
        tlats: ok(7.867),
        everystate: ok(15.776),
        tlc: ok(49.518),
        quint: ok(107.958),
      },
      {
        rubric: 'TwoPhase',
        detail: '10 RMs',
        scale: '61,515,776',
        spock: ok(0.68),
        warpspec: ok(0.727),
        tlats: ok(57.08),
        everystate: ok(117.895),
        tlc: err('timeout >2m'),
        quint: err('timeout >2m'),
      },
      {
        rubric: 'TwoPhase',
        detail: '11 RMs',
        scale: '366,993,408',
        spock: ok(4.06),
        warpspec: ok(5.69),
        tlats: err('timeout >2m'),
        everystate: err('timeout >2m'),
        tlc: err('timeout >2m'),
        quint: err('timeout >2m'),
      },
      {
        rubric: 'TCommit',
        detail: '14 RMs',
        scale: '4,799,352',
        spock: ok(0.088),
        warpspec: ok(0.268),
        tlats: ok(12.987),
        everystate: ok(79.57),
        tlc: ok(45.249),
        quint: ok(36.986),
      },
      {
        rubric: 'ReadersWriters',
        detail: '4 actors',
        scale: '2,192,020',
        spock: ok(0.214),
        warpspec: ok(0.254),
        tlats: ok(1.179),
        everystate: ok(8.607),
        tlc: ok(6.33),
        quint: ok(22.973),
      },
      {
        rubric: 'EWD426 TokenRing',
        detail: '7 nodes',
        scale: '823,543',
        spock: ok(0.115),
        warpspec: ok(3.577),
        tlats: ok(0.803),
        everystate: ok(0.426),
        tlc: ok(1.745),
        quint: ok(7.189),
      },
    ],
  },
  {
    title: 'Protocol & mega-state models (up to 562M exact states)',
    rows: [
      {
        rubric: 'Bakery',
        detail: 'two_procs',
        scale: '655,200',
        spock: ok(0.239),
        warpspec: ok(67.722),
        tlats: ok(2.073),
        everystate: ok(2.23),
        tlc: ok(5.33),
        quint: na(),
      },
      {
        rubric: 'LamportMutex',
        detail: 'three_procs',
        scale: '724,274',
        spock: ok(0.108),
        warpspec: ok(0.467),
        tlats: ok(1.331),
        everystate: ok(1.14),
        tlc: ok(4.15),
        quint: err('TLC error'),
      },
      {
        rubric: 'PaxosCommit',
        detail: 'two_rms',
        scale: '1,321,761',
        spock: ok(0.121),
        warpspec: ok(0.27),
        tlats: ok(4.161),
        everystate: ok(4.84),
        tlc: ok(21.56),
        quint: na(),
      },
      {
        rubric: 'CF1S Folklore',
        detail: 'four_procs · LTL',
        scale: '2,057,174',
        spock: ok(1.0),
        warpspec: ok(0.304, 'safety only', true),
        tlats: ok(10.526),
        everystate: ok(6.52),
        tlc: ok(30.9),
        quint: na(),
      },
      {
        rubric: 'Boulanger',
        detail: 'three_procs',
        scale: '7,866,982',
        spock: ok(1.919, 'CPU'),
        warpspec: ok(0.303, 'GPU'),
        tlats: ok(5.5),
        everystate: ok(29.11),
        tlc: ok(34.87),
        quint: na(),
      },
      {
        rubric: 'Slush',
        detail: 'medium',
        scale: '9,886,336',
        spock: ok(3.524, 'CPU'),
        warpspec: ok(0.325, 'GPU'),
        tlats: ok(7.785),
        everystate: ok(18.03),
        tlc: ok(45.02),
        quint: na(),
      },
      {
        rubric: 'DijkstraMutex',
        detail: 'four',
        scale: '33,288,512',
        spock: ok(0.298),
        warpspec: ok(0.425),
        tlats: ok(53.926),
        everystate: ok(36.27),
        tlc: ok(88.31),
        quint: na(),
      },
      {
        rubric: 'EWD998',
        detail: 'N = 4',
        scale: '248,006,200',
        spock: ok(1.65),
        warpspec: ok(37.745),
        tlats: err('timeout >2m'),
        everystate: err('timeout >2m'),
        tlc: ok(401.5),
        quint: na(),
      },
      {
        rubric: 'KeyValueStore',
        detail: 'k2v2t4',
        scale: '343,576,953',
        spock: ok(4.54),
        warpspec: ok(8.862),
        tlats: err('timeout >2m'),
        everystate: err('timeout >2m'),
        tlc: err('timeout >2m'),
        quint: na(),
      },
      {
        rubric: 'LamportMutex',
        detail: 'N = 4, C = 5',
        scale: '561,679,480',
        spock: ok(17.86),
        warpspec: ok(72.329),
        tlats: err('timeout >2m'),
        everystate: err('timeout >2m'),
        tlc: ok(1824),
        quint: err('TLC error'),
      },
    ],
  },
  {
    title: 'Unbounded inductive proofs (any N · spock prove)',
    rows: [
      {
        rubric: 'TCommit',
        detail: 'any N',
        scale: '5 VCs',
        spock: ok(0.02, '10 ms cached'),
        warpspec: na('n/a'),
        tlats: na('TLAPM'),
        everystate: na('n/a'),
        tlc: na('n/a'),
        quint: na('n/a'),
      },
      {
        rubric: 'Simple',
        detail: 'any N',
        scale: '48 VCs',
        spock: ok(0.11, '30 ms cached'),
        warpspec: na('n/a'),
        tlats: na('TLAPM'),
        everystate: na('n/a'),
        tlc: na('n/a'),
        quint: na('n/a'),
      },
      {
        rubric: 'LockHS',
        detail: 'any N',
        scale: '115 VCs',
        spock: ok(0.13, '10 ms cached'),
        warpspec: na('n/a'),
        tlats: na('TLAPM'),
        everystate: na('n/a'),
        tlc: na('n/a'),
        quint: na('n/a'),
      },
      {
        rubric: 'CRDT',
        detail: 'any N',
        scale: '116 VCs',
        spock: ok(0.37, '10 ms cached'),
        warpspec: na('n/a'),
        tlats: na('TLAPM'),
        everystate: na('n/a'),
        tlc: na('n/a'),
        quint: na('n/a'),
      },
      {
        rubric: 'Bakery',
        detail: 'any N',
        scale: '777 VCs',
        spock: ok(0.33, '40 ms cached'),
        warpspec: na('n/a'),
        tlats: na('TLAPM'),
        everystate: na('n/a'),
        tlc: na('n/a'),
        quint: na('n/a'),
      },
    ],
  },
];

const fmtTime = (secs: number): string => {
  if (secs < 1) return `${Math.round(secs * 1000)} ms`;
  if (secs >= 100) return `${Math.round(secs).toLocaleString('en-US')} s`;
  return `${secs.toFixed(2)} s`;
};

function renderCell(cell: Cell, bestSecs: number | null): string {
  if (cell.kind === 'ok') {
    const isBest = !cell.excludedFromBest && bestSecs !== null && cell.secs === bestSecs;
    const sub = cell.sub ? `<span class="bm-sub">${esc(cell.sub)}</span>` : '';
    return `<td class="bm-cell bm-ok${isBest ? ' bm-best' : ''}"><span class="bm-val">${esc(fmtTime(cell.secs))}</span>${sub}</td>`;
  }
  if (cell.kind === 'err') {
    return `<td class="bm-cell bm-err"><span class="bm-val">${esc(cell.label)}</span></td>`;
  }
  return `<td class="bm-cell bm-na"><span class="bm-val">${esc(cell.label ?? '—')}</span></td>`;
}

function renderRow(row: MatrixRow): string {
  const cells = [row.spock, row.warpspec, row.tlats, row.everystate, row.tlc, row.quint];
  const okSecs = cells.flatMap((c) => (c.kind === 'ok' && !c.excludedFromBest ? [c.secs] : []));
  const best = okSecs.length > 0 ? Math.min(...okSecs) : null;
  return `<tr>
    <th scope="row"><span class="bm-name">${esc(row.rubric)}</span><span class="bm-detail">${esc(row.detail)}</span></th>
    <td class="bm-scale">${esc(row.scale)}</td>
    ${cells.map((c) => renderCell(c, best)).join('')}
  </tr>`;
}

export function benchmarksPage(): string {
  const tbody = GROUPS.map(
    (g) => `<tr class="bm-group-row"><th colspan="8" scope="colgroup">${esc(g.title)}</th></tr>
    ${g.rows.map(renderRow).join('\n')}`,
  ).join('\n');

  return pageShell({
    active: 'benchmarks',
    title: 'Benchmarks — spock',
    ogUrl: 'https://spock.leostera.dev/benchmarks',
    description:
      'Rubric-by-engine benchmark matrix comparing spock, warpspec, tla-ts, everystate, TLC, and Quint on Apple M4 Pro across finite models, mega-state GPU runs, and unbounded proofs.',
    body: [
      pageHero({
        id: 'bench-title',
        title: 'Benchmarks',
        ledeHtml: `End-to-end wall time across every rubric and engine on Apple M4 Pro (12 workers, 16-core Metal GPU, 120 s timeout). Exact-state verification with zero lossy fingerprints, reproduced from <a class="inline-link" href="${REPO}/blob/main/bench/results/2026-12-10-checkers.json"><code>bench/results/2026-12-10-checkers.json</code></a>.`,
        extraHtml: `<div class="bm-legend" aria-label="Cell legend">
        <span class="bm-pill bm-pill-ok">Passed (time · exact states)</span>
        <span class="bm-pill bm-pill-err">Timeout (&gt;2m) / error</span>
        <span class="bm-pill bm-pill-na">Unsupported / no port</span>
      </div>`,
      }),
      sectionBand({
        label: 'Benchmark matrix',
        content: `<div class="table-card bm-wrap">
        <table class="bm-table">
          <thead>
            <tr>
              <th scope="col">Rubric</th>
              <th scope="col" class="bm-scale-head">States / VCs</th>
              <th scope="col" class="bm-ours-head">spock</th>
              <th scope="col">warpspec</th>
              <th scope="col">tla-ts</th>
              <th scope="col">everystate</th>
              <th scope="col">TLC</th>
              <th scope="col">Quint</th>
            </tr>
          </thead>
          <tbody>
            ${tbody}
          </tbody>
        </table>
      </div>`,
      }),
    ].join('\n\n'),
  });
}
