import Test262SmSuperPatternRound

/-!
Both calls complete against one receiver. Each setter mutates a freshly allocated log. The first log survives the second invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperPattern
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

open SmSuperAbsent (Caught caught issue after methodObject)

open SmSuperDispatch (number)
open Objects.Iteration

open SmSuperDelete (install installed Installed)


abbrev approved := checks

theorem retained {h : Store} {i : Nat} {o : Object}
    (slot : h.node i = some o) (p : Program) :
    (done p h).node i = some o := by
  have old : i ≠ h.nodes.length := Nat.ne_of_lt (Heap.node_lt slot)
  have waiting : (interim h (v p)).node i = some o :=
    (Heap.node_setNode_other _ old _).trans (Heap.allocate_preserves
      (Heap.allocate_preserves (Heap.allocate_preserves slot _) _) _)
  exact (Heap.node_setNode_other _ old _).trans (Heap.allocate_preserves waiting _)

structure Runs (p : Program) : Prop where
  matched : Matched p
  setup : Realm p
  props : Round p (runStart p) "testProps" 19
  elems : Round p (done p (runStart p)) "testElems" 20
  distinct : (runStart p).nodes.length < (done p (runStart p)).nodes.length
  prior : (done p (done p (runStart p))).node (runStart p).nodes.length =
    some (two (v p) (w p))

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,checks_iff]
  refine ⟨fun m => ?_, fun r => r.matched⟩
  have s : Stable p (runStart p) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have dot : Round p (runStart p) "testProps" 19 := round s m rfl rfl
  exact ⟨m,built p,dot,round dot.nextCall m rfl rfl,Heap.node_lt dot.log,retained dot.log p⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {source : String} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmSuperPattern
