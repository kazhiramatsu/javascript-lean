import Test262SmClassStashBase

/-!
The failed second bind preserves the newly allocated base receiver, the earlier memoized result and both outer arrow bindings. The final SameValue comparison observes the memoized object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassStash
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open Classes.Derived (State Env install intrinsic functionPrototype objectPrototype)

open SmClassEval (Activation Leaf execute rejectThis instanceObj create bound bindNow)
open Classes.Derived (lower)
open SmClassArrow (Code Closure Live Invoked save call read denied early late)

def id (p : Program) := (returned p none (unbound p)).1

def filled (p : Program) :=
  let t := (returned p none (unbound p)).2
  {t with frame:={t.frame with self:=some (id p)}}

def last (p : Program) :=
  let t := invoked (filled p)
  {t with errors:=next .reference t.errors}

theorem live_created {c s} (live : Live c s) (p : Program) : Live c (created p s) :=
  ⟨live.frame,live.slot,Heap.allocate_preserves
    (Heap.allocate_preserves live.allocated (instanceObj s)) (literal p)⟩

theorem live_filled {p} (c : Closure) (live : Live c (unbound p)) : Live c (filled p) :=
  ⟨live.frame,live.slot,(live_created live p).allocated⟩

theorem live_last {p} (c : Closure) (live : Live c (filled p)) : Live c (last p) :=
  ⟨live.frame,live.slot,Heap.allocate_preserves live.allocated (instanceObj (filled p))⟩

structure Initialized (p : Program) : Prop where
  record : Captures p (unbound p)
  consumed : Invoked (superCall p none) (superArrow p) (unbound p)
    (.normal (.object (id p))) (filled p)
  binding : (filled p).frame.self = some (id p)
  actual : (filled p).frame.env.h.node (id p) = some (literal p)
  distinct : id p ≠ (unbound p).frame.env.h.nodes.length
  old : (filled p).frame.env.h.node (unbound p).frame.env.h.nodes.length =
    some (instanceObj (unbound p))
  retained : Captures p (filled p)

theorem initialized {p} (ok : Failed p) : Initialized p := by
  have probe := ok.probe (superCall p none)
  have cs := probe.2.2.1
  have made := first_result p (unbound p)
  have actual := (first_call probe.2.2.2 p).2
  refine ⟨cs,⟨cs.first,actual⟩,rfl,made.2.2.1,?_,made.2.2.2.1,
    ⟨live_filled _ cs.first,live_filled _ cs.second⟩⟩
  have eq : id p = (unbound p).frame.env.h.nodes.length + 1 := made.2.1
  rw [eq]
  exact Nat.succ_ne_self _

structure Preserved (p : Program) : Prop where
  again : Invoked (superCall p (some (id p))) (superArrow p) (filled p)
    (.thrown (.object (filled p).errors.nodes.length)) (last p)
  denied : Classes.Derived.bindReceiver none (id p) (invoked (filled p)).frame =
    some (.raised .repeated,(invoked (filled p)).frame)
  checked : Checked .reference (filled p).errors (last p).errors
  advanced : (last p).frame.env.h.nodes.length = (filled p).frame.env.h.nodes.length + 1
  fresh : (last p).frame.env.h.node (filled p).frame.env.h.nodes.length =
    some (instanceObj (filled p))
  old : (last p).frame.env.h.node (id p) = some (literal p)
  receiver : (last p).frame.self = some (id p)
  retained : Captures p (last p)
  readBack : Invoked (superCall p (some (id p))) (thisArrow p) (last p)
    (.normal (.object (id p))) (read (last p))

theorem Initialized.preserves {p} (ok : Initialized p) : Preserved p := by
  have keep := again_result p (filled p) (id p) ok.actual
  have second := repeated ok.binding p
  have reader := live_last _ ok.retained.second
  have ready := (SmIntrinsicError.initial.after .reference).after .reference
  exact ⟨⟨ok.retained.first,second.2⟩,second.1,ready.checked .reference,keep.2.2.2,
    (constructed p (filled p)).2.2.1,keep.2.2.1,ok.binding,
    ⟨live_last _ ok.retained.first,reader⟩,late reader rfl ok.binding _⟩

def compare (p : Program) : Bool :=
  let c := superArrow p
  let readThis := thisArrow p
  match call (superCall p none) c (unbound p) with
  | (.normal (.object k),s) =>
    match call (superCall p (some k)) c s with
    | (.thrown _,t) =>
      match call (superCall p (some k)) readThis t with
      | (.normal v,_) => Properties.same v (.object k)
      | _ => false
    | _ => false
  | _ => false

theorem Initialized.compares {p} (ok : Initialized p) : compare p = true := by
  have keeps := ok.preserves
  unfold compare
  dsimp only
  rw [ok.consumed.called]
  dsimp only
  rw [keeps.again.called]
  dsimp only
  rw [keeps.readBack.called]
  exact (Properties.same_iff _ _).mpr rfl

end JsProof.Test262.SmClassStash
