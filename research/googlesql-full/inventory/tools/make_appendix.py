"""Prints the table per group of the study (Markdown) from groups.json. usage: make_appendix.py <groups.json>"""
import json,sys
sys.stdout.reconfigure(encoding='utf-8',newline='\n')
g=json.load(open(sys.argv[1],encoding='utf-8'))
print('| 記号 | 機能群 | 分類 | 分類の理由 | 今の段階 | 到達できる段階 | 阻むもの | 規模・難度 | 使うプロジェクト（81 のうち） |\n|---|---|---|---|---|---|---|---|---|')
for k,v in g.items(): print('| '+' | '.join([k,v['title'],v['classes'],v['class_reason'],v['level_today'],v['level_reachable'],v['blocked_by'],v['size']+'・'+v['difficulty'],str(v['practice']['projects'])])+' |')
