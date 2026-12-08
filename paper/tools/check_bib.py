"""Look up every bib entry whose note says "verify" on Crossref and print the best match,
so a human can compare authors, venue and year. Report only; never edits the bib."""
import json, re, sys, urllib.parse, urllib.request

src = open(sys.argv[1], encoding="utf-8").read()
entries = re.split(r"\n(?=@)", src)
for e in entries:
    m = re.match(r"@(\w+)\{([^,]+),", e.strip())
    if not m or not re.search(r"note\s*=.*verify", e, re.I):
        continue
    key = m.group(2)
    t = re.search(r"title\s*=\s*\{(.+?)\},?\s*\n", e, re.S)
    a = re.search(r"author\s*=\s*\{(.+?)\},?\s*\n", e, re.S)
    title = re.sub(r"[{}\\]", "", t.group(1)) if t else ""
    q = urllib.parse.urlencode({"query.bibliographic": title, "rows": 2})
    req = urllib.request.Request("https://api.crossref.org/works?" + q,
                                 headers={"User-Agent": "bib-check/0.1"})
    print(f"== {key}\n   bib title:   {title}\n   bib authors: {a.group(1) if a else ''}")
    try:
        items = json.load(urllib.request.urlopen(req, timeout=30))["message"]["items"]
    except Exception as ex:  # report and continue
        print(f"   lookup failed: {ex}")
        continue
    for it in items:
        auth = ", ".join(f"{x.get('given','')} {x.get('family','')}".strip() for x in it.get("author", []))
        year = (it.get("issued", {}).get("date-parts") or [[None]])[0][0]
        print(f"   crossref: {it.get('title',[''])[0]} | {auth} | {(it.get('container-title') or [''])[0]} | {year} | doi:{it.get('DOI')}")
