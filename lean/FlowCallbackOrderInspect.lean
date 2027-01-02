import FlowCallbackOrderJoin

/-!
The original certificate also checks the numeric slot descriptors,
writable length and prototype before rendering. Keep this stronger
postcondition and both inherited method reads in execution order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallbackOrderComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object ObjectId)
open Objects
open GeneratorMeta (V key num)
open Values (Number Text)
open SortScripts (Realm)
open CallbackOrder (Setup Sign Schedule Admitted Correct Wrote elements slots descending
  base callback method dispatch)
variable {A B : Type} {strict : Bool} {h t u : Realm} {s : Setup}
  {xs ys : List Nat} {p : CallbackOrder.Program}
open Flow.Linear.Gate (receiving)
open SearchEffects.HookFlow (load load_effect)

def cells (o : Object) : Nat → List V → Code Realm Unit
  | _,[] => .done ()
  | k,v::tail => require (o.own (Assign.indexKey k) = some (.fresh v)) <| cells o (k+1) tail

theorem cells_iff (o : Object) (i : Nat) (vs : List V) :
    Trace (cells o i vs) h () t ↔ CallbackOrder.cells o i vs = true ∧ h = t := by
  induction vs generalizing i with
  | nil =>
    rw [cells,done_iff,CallbackOrder.cells]
    exact and_congr ⟨fun _ => rfl,fun _ => rfl⟩ Iff.rfl
  | cons v rest ih =>
    rw [cells,Trace,Flow.VM.execution_iff,require_iff,← Flow.VM.execution_iff,
      CallbackOrder.cells,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
    exact and_congr Iff.rfl (ih _)

def inspect (i : ObjectId) (ns : List Nat) : Code Realm Unit :=
  .read fun h => fetch (h.node i) fun o =>
    require (Arrays.lengthOf o = some (ns.length,true)) <|
    require (o.prototype = some ArrayScripts.arrayProto) <|
    cells o 0 (elements ns)

theorem inspect_iff {i} :
    Trace (inspect i xs) h () t ↔ CallbackOrder.stored h i xs = true ∧ h = t := by
  rw [inspect,Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,CallbackOrder.stored]
  cases h.node i with
  | none => exact ⟨(fun e => nomatch e),(fun e => nomatch e.1)⟩
  | some o =>
    dsimp only [fetch]
    rw [require_iff,require_iff,←Flow.VM.execution_iff,Bool.and_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq, and_assoc,and_assoc]
    exact and_congr Iff.rfl (and_congr Iff.rfl (cells_iff ..))

abbrev converter := JoinScripts.convert NumberText.render

def toText (i : ObjectId) : Code Realm Text :=
  (load i JoinScripts.Method.stringify.key).bind fun
    | .normal (.object f) => require (f = JoinScripts.Method.stringify.slot) <|
      (Flow.JoinDispatch.stringify (hooks converter) dispatch (.object i)).bind fun
        | .normal (.primitive (.text text)) => .done text
        | _ => .blocked "toString did not return text"
    | _ => .blocked "toString method missing"

theorem toText_eq (i h) : effect (toText i) h = CallbackOrder.toText h i := by
  rw [toText,CallbackOrder.toText]
  apply receiving (load_effect ..)
  intro result t
  rcases result with (_|f|_)|_|_ <;> try rfl
  dsimp only
  rw [require_eq]
  apply continue_eq;intro _
  apply receiving (effect_of_implements
    (Flow.JoinDispatch.stringify_iff (hookModels converter) _) t)
  intro r u
  rcases r with (d|_|_)|_|_ <;> try rfl
  cases d <;> rfl

theorem rendered {i text} (ok : Trace (toText i) h text u) :
    ∃ t, Get SearchEffects.total h i JoinScripts.Method.stringify.key (.object i)
      h.nodes.length (.normal (.object JoinScripts.Method.stringify.slot),t) ∧
      ArrayJoin.Stringifies dispatch t (.object i) (.normal (.primitive (.text text)),u) := by
  rw [Trace,trace_iff,toText_eq] at ok
  exact CallbackOrder.rendered ok

end JsProof.Test262.CallbackOrderComposition
