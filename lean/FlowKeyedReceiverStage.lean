import FlowKeyedReceiverConstructor
import FlowKeyedInsertionSelect

/-!
Restore locals only at the statement boundary. Prior to the call the
method and Function.prototype.call are resolved on the original value,
then the explicit receiver, the key and the second argument are evaluated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedInsertComposition
open Values Objects Flow.Linear KeyedInsert
open GeneratorMeta (V key flag num str Probe repack)
open KeyedTable (Reply Leaf Base)
open KeyedTableComposition (expect)
open KeyedShape (Helper)
open KeyedGate (Trace)
open KeyedProbe (discard)
variable {s t : KeyedTable.State} {i : ObjectId} {v : V} {site : Site} {c : Claim}
  {xs ys : List Command} {p : KeyedInsert.Program} {use : Helper} {strict : Bool}


open KeyedTableComposition (constructPlan atom)

def bindLocal : Option Var → Plan Unit
  | none => .done ()
  | some x => (constructPlan (.direct x.kind) .omit).bind fun obj =>
    .read fun t => .write (KeyedTable.assign t .mutableVar x.name obj) (.done ())

theorem bind_eq (x : Option Var) (s : KeyedTable.State) :
    store (bindLocal x) s = bindVar s x := by
  cases x with
  | none => rfl
  | some =>
    rw [bindLocal,bindVar]
    apply store_on (KeyedTableComposition.construct_eq ..)
    intro v t;rfl

theorem bind_iff {x : Option Var} : Trace (bindLocal x) s () t ↔ Bound s t x := by
  rw [Trace,store_trace,bind_eq]
  refine ⟨bound,?_⟩
  intro ok
  cases x with
  | none => exact congrArg some (Eq.symm ok)
  | some =>
    obtain ⟨_,_,made,rfl⟩ := ok
    exact repack (KeyedTable.construct_iff.mpr made) rfl

def callSite (t : KeyedTable.State) (i : ObjectId) (op : Keyed.Insert.Op) : Query.Op Site :=
  (KeyedRequestComposition.site t i op).bind fun a =>
  (expect t.heap a.id (key "call") (.object KeyedTable.callId)).bind fun _ => .done a

theorem callSite_eq (t : KeyedTable.State) (i : ObjectId) (op : Keyed.Insert.Op) :
    Query.eval (callSite t i op) = (do
      let a ← select t i op
      KeyedTable.verifyRead t.heap a.id (key "call") (.object KeyedTable.callId)
      return a) := by
  rw [callSite,Query.bind,KeyedRequestComposition.site_eq]
  apply continue_eq;intro _
  rw [Query.bind,KeyedTableComposition.expect_eq];rfl

def stage (a : Attempt) : Plan KeyedInsert.Request :=
  (bindLocal a.inside).bind fun _ =>
  (atom a.base).bind fun
    | .object i => .read fun t =>
      (isolate () (callSite t i a.op)).bind fun (site,_) =>
      (KeyedTableComposition.start a.receiver).bind fun self =>
      (atom a.keyExpr).bind fun k =>
      (argument a.argument).bind fun v =>
        .done ⟨site.owner,a.op,self,k,v⟩
    | _ => .blocked "method requires object"

theorem stage_eq (a : Attempt) (s : KeyedTable.State) :
    effect (stage a) s = KeyedInsert.stage s a := by
  rw [stage,Flow.Linear.resume,bind_eq,KeyedInsert.stage]
  apply continue_eq;intro u
  rw [Flow.Linear.sequence,KeyedTableComposition.atom_eq]
  apply continue_eq;rintro ⟨v,t⟩
  cases v with
  | object i =>
    dsimp only [effect]
    rw [Flow.Linear.sequence,isolate_eq,Query.result,callSite_eq]
    cases select t i a.op with
    | none => rfl
    | some site =>
      dsimp only [Bind.bind,Option.bind]
      cases KeyedTable.verifyRead t.heap site.id (key "call") (.object KeyedTable.callId) with
      | none => rfl
      | some =>
        dsimp only [Bind.bind,Option.bind,Option.map,Pure.pure]
        rw [Flow.Linear.sequence,KeyedTableComposition.start_eq]
        apply continue_eq;rintro ⟨self,u⟩
        dsimp only
        rw [Flow.Linear.sequence,KeyedTableComposition.atom_eq]
        apply continue_eq;rintro ⟨k,w⟩
        dsimp only
        rw [Flow.Linear.sequence,argument_eq]
        rfl
  | _ => rfl

theorem stage_iff {a : Attempt} {q : KeyedInsert.Request} :
    Trace (stage a) s q t ↔ Prepared s a q t := by
  rw [Trace,trace_iff,stage_eq]
  refine ⟨prepared,?_⟩
  rintro ⟨locals,i,h,b,u,w,first,base,site,fn,receiver,k,arg,owner,op⟩
  have hit := bind_iff.mpr first
  rw [Trace,store_trace,bind_eq] at hit
  refine repack hit (repack base (repack (select_iff.mpr site) (repack
    (KeyedTable.verify_iff.mpr fn) (repack (KeyedTable.base_iff.mpr receiver)
      (repack k (repack arg ?_))))))
  cases q
  dsimp only at owner op
  cases owner;cases op;rfl

end JsProof.Test262.KeyedInsertComposition
