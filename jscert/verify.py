from pathlib import Path
import re,csv,collections,json
rows=list(csv.DictReader(open('rules.csv')))
names={r['constructor'] for r in rows}
assert len(names)==len(rows)==938
assert sum(int(r['premises']) for r in rows)==1635
assert sum(int(r['guards']) for r in rows)==615
assert all(len(r['premise_order'].split(';'))==int(r['premises']) if r['premise_order'] else int(r['premises'])==0 for r in rows)
lines=Path('JRules.lean').read_text().splitlines()
for r in rows:assert lines[int(r['lean_line'])-1].startswith('  | '+r['constructor']+' ')
def audit(p):
 a=Path(p).read_text()
 z=re.findall(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",a)
 assert z and len(z)==a.count("'JsProof."),p
 for k,v in z:assert set(re.split(',\\s*',v.strip()))<=set(['','propext','Classical.choice','Quot.sound']),(k,v)
 return [k for k,v in z]
entries=audit('intro.audit')
assert len(entries)==938 and {'JsProof.JSCert.Derives.'+k for k in names}==set(entries)
assert len(audit('checks.audit'))==18
import verify_sources
verify_sources.check()
refs=collections.defaultdict(list)
for f in ['JOrdinary.lean','JFinally.lean']:
 for k in set(re.findall(r'Derives\.(red_\w+)',Path(f).read_text())):
  assert k in names;refs[f].append(k)
for k,v in refs.items():print(k,len(v))
print('constructors',len(names),'intro',len(entries),'premises',sum(int(r['premises']) for r in rows))
print('extra audits',len(audit('checks.audit')))
print('totals',collections.Counter(r['judgement'] for r in rows))
ops=list(csv.DictReader(open('operations.csv')))
assert len(ops)==len(set((r['symbol'],r['arity']) for r in ops))==1020
spec=Path('JSpecialize.log').read_text()
assert set(re.findall(r"^Derives\.(red_[\w']+)",spec,re.M))==names
assert len(audit('JRegression.log'))==3
log=Path('JRegression.log').read_text()
assert 'dispatch 1020\nexpected 28\n' in log
print('specialized',len(names),'routes',collections.Counter(r['route'] for r in ops))
print(log)
typed=list(csv.DictReader(open('typed-rules.csv')))
assert len(typed)==938 and {r['constructor'] for r in typed}==names
src=Path('JTyped.lean').read_text().splitlines()
intro=Path('JTIntro.lean').read_text().splitlines()
for r,orig in zip(typed,rows):
 k=r['constructor']
 assert k==orig['constructor'] and r['judgement']==orig['judgement']
 assert r['guards']==orig['guards'] and int(r['children'])+int(r['guards'])==int(orig['premises'])
 assert src[int(r['lean_line'])-1].startswith('  | '+k+' ')
 assert intro[int(r['intro_line'])-1].startswith('theorem '+k+' ')
 assert not re.search(r'\b(B|Model|String|T|sortOK)\b',r['binders'])
sigrows=list(csv.DictReader(open('typed-ops.csv')))
assert {(r['symbol'],r['arity']) for r in sigrows}=={(r['symbol'],r['arity']) for r in ops}
ta=audit('JTAudit.log')
assert len(ta)==938 and set(ta)=={'JsProof.JSCert.Typed.Derives.'+k for k in names}
assert len(audit('JTChecks.log'))==5
assert 'typed checks 8' in Path('JTChecks.log').read_text()
assert Path('JTChecks.lean').read_text().count('#check_failure ')==10
print('typed rules',len(typed),'typed intro audits',len(ta),'typed operation rows',len(sigrows))
print('typed auxiliary audits 5, negative type checks 10, runtime checks 8')
assert len(audit('JTBridge.log'))==2
print('literal evaluation audits 2')
tot=list(csv.DictReader(open('totality.csv')))
assert [{k:r[k] for k in sigrows[0]} for r in tot]==sigrows
routes={(r['symbol'],r['arity']):r['route'] for r in ops}
srcs={m:Path(m+'.lean').read_text().splitlines() for m in {r['module'] for r in tot}}
for r in tot:
 assert routes[r['symbol'],r['arity']]==r['route']
 line=srcs[r['module']][int(r['lean_line'])-1]
 assert line.startswith('theorem '+r['theorem']+' ') and line.split(' := by')[0]==r['statement']
 if r['function']!='elaborated':
  assert ' : Safe (@F.'+r['function'] in line
  assert r['theorem']=='total_'+r['function']
a=audit('totality.audit')
extra=['accept_iff','success_unique','parseAny','invalidAccessor','makeAccessor','initial_ok']
assert len(a)==len(set(a))==1030
assert set(a)=={'JsProof.JSCert.Typed.Total.'+n for n in [r['theorem'] for r in tot]+extra}
print('totality',len(tot),'operations',len(routes),'audits',len(a),collections.Counter(r['domain'] for r in tot))
checked=re.findall(r'^def (\S+) .*: Clean ',Path('JChecked.lean').read_text(),re.M)
assert len(checked)==1019 and set(checked)=={r['function'] for r in tot}-{'elaborated'}
print('checked helpers',len(checked))
ac=audit('checked.audit')
more=['rejected_iff','unrestricted_false','boolValueClean','descriptorExample','checkedAbnormal','emptyValues']
assert len(ac)==1025 and set(ac)=={'JsProof.JSCert.Typed.Total.'+k for k in more+['Checked.'+n for n in checked]}
assert Path('JUse.lean').read_text().count('#check_failure ')==2
print('checked audits',len(ac),'negative type checks 2')

# Additional proof obligations have their own exact inventories.
import audit_decls
audit_decls.check(audit)
import routes as route_certificates
route_certificates.check(audit)
import sites_proofs
groups=sites_proofs.check(audit)
for name,group in groups.items():print(name,len(group))
assert len(groups['sites-summary.csv']) == len(names)
import preservation_audit
print("preservation audits", len(preservation_audit.check(audit)))
import erase_audit
erased = erase_audit.check(audit)
assert len(erased['erase-rules.csv']) == len(names)
print("erasure rows", len(erased['erase-rules.csv']))
import erase_execution
projection = erase_execution.check(audit)
assert len(projection['erase-execution.csv']) == len(names)
print("execution erasure rows", len(projection['erase-execution.csv']))
import restore_rules
restored = restore_rules.check(audit)
assert len(restored['restore-rules.csv']) == len(names)
print("restoration rows", len(restored['restore-rules.csv']))
import restore_strings
restore_strings.check(audit)
import flow_audit
flow_audit.check(audit)
import models
models.check(audit)
import source_projection
source_projection.check(audit)
import source_bits
source_bits.check(audit)
import source_fields
source_fields.check(audit)
import source_global
source_global.check(audit)
import source_coercion
source_coercion.check(audit)
import source_string
source_string.check(audit)
import source_replay
source_replay.check(audit)
import source_numeric
source_numeric.check(audit)
import source_index
source_index.check(audit)
import source_blocked
source_blocked.check(audit)
import source_own
source_own.check(audit)
import source_box
source_box.check(audit)
import source_copy
source_copy.check(audit)
import source_get
source_get.check(audit)
import source_get_only
source_get_only.check(audit)
import source_read
source_read.check(audit)
import source_inherited
source_inherited.check(audit)
import source_define
source_define.check(audit)
import source_reject
source_reject.check(audit)
import source_getter
source_getter.check(audit)
import source_receiver
source_receiver.check(audit)
import source_put
source_put.check(audit)
import source_add
source_add.check(audit)
import source_write
source_write.check(audit)
import source_ref
source_ref.check(audit)
import source_access
source_access.check(audit)
import source_setter
source_setter.check(audit)
import source_prevent
source_prevent.check(audit)
import source_abrupt
source_abrupt.check(audit)
import source_discard
source_discard.check(audit)
import source_push
source_push.check(audit)
import source_push_effect
source_push_effect.check(audit)
import source_push_getter
source_push_getter.check(audit)
import source_named
source_named.check(audit)
import source_for_init
source_for_init.check(audit)
import source_for_spin
source_for_spin.check(audit)
import source_push_repeat
source_push_repeat.check(audit)
import source_for_flow
source_for_flow.check(audit)
import source_for_input
source_for_input.check(audit)
import source_mutable
source_mutable.check(audit)
import source_formal
source_formal.check(audit)
import source_immutable
source_immutable.check(audit)
import source_arguments
source_arguments.check(audit)
import source_binding
source_binding.check(audit)
import source_entering
source_entering.check(audit)
import source_default_call
source_default_call.check(audit)
import source_creation
source_creation.check(audit)
import source_pipe
source_pipe.check(audit)
import source_pipeline
source_pipeline.check(audit)
import source_invoke
source_invoke.check(audit)
import source_nested
source_nested.check(audit)
import source_tree
source_tree.check(audit)
import source_call_reader
source_call_reader.check(audit)
import source_call_visit
source_call_visit.check(audit)
import source_call_order
source_call_order.check(audit)
import source_call_position
source_call_position.check(audit)
import source_call_diagnostic
source_call_diagnostic.check(audit)
import source_call_report
source_call_report.check(audit)
