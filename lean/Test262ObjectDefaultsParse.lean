import Test262ObjectDefaultsSyntax

/-!
Read all initial literals, the single method-bearing declaration, the
direct invocation, optional alias and complete assertion suffix. The
ordinary and generator method profiles share the same argument grammar.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ObjectDefaults
open Values
open Defaults (Item Input Initializer Formal Callee Call Action Post Globals
  Env Status Expected Event Bound Chosen Ran Delivered Launch Completes
  Started Checked splitBind actuals lookup)

namespace Read
open Defaults.Read (setup name take star list formal body invoke aliasRef posts)

def raw (ts : Tokens) : Option Program := do
  let (globals,ts) ← setup [] (ts.length+1) ts
  let (owner,ts) ← name (← take [.word "var"] ts)
  let ts ← take [.eq,.lc] ts
  let (generator,ts) := star ts
  let (member,ts) ← name ts
  let (params,ts) ← list formal ts
  let (actions,ts) ← body [] (ts.length+1) (← take [.lc] ts)
  let ts ← take [.rc,.semi] ts
  let method := callee owner member generator
  let (call,ts) ← invoke method ts
  let (aliasName,ts) ← aliasRef method ts
  let post ← posts method aliasName [] (ts.length+1) ts
  return ⟨globals,owner,member,generator,params,actions,call,aliasName,post⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let p ← Read.raw ts
  if p.valid then some p else none

theorem parsed {ts p} (ok : parse ts = some p) : Read.raw ts = some p ∧ p.valid = true := by
  rw [parse] at ok
  obtain ⟨program,found,ok⟩ := splitBind ok
  change (if program.valid then some program else none) = some p at ok
  split at ok
  · rename_i yes
    cases ok
    exact ⟨found,yes⟩
  · cases ok

theorem alias_distinct {p : Program} {alias} (source : p.valid = true)
    (aliased : p.aliasName = some alias) :
    alias ≠ p.owner ∧ alias ∉ p.setup.map Prod.fst := by
  rw [Program.valid,Bool.and_eq_true,Bool.and_eq_true,Program.distinct,Bool.and_eq_true] at source
  have fresh := source.1.1.2
  rw [aliased] at fresh
  change (!Defaults.Read.present alias (p.owner :: p.setup.map Prod.fst)) = true at fresh
  rw [Bool.not_eq_true'] at fresh
  have disjoint : alias ∉ p.owner :: p.setup.map Prod.fst := by
    intro member
    exact Bool.false_ne_true (fresh.symm.trans (Defaults.Read.present_iff.mpr member))
  constructor
  · intro eq
    subst alias
    exact disjoint (.head _)
  · intro member
    exact disjoint (.tail _ member)
end JsProof.Test262.ObjectDefaults
