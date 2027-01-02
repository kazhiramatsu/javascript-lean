import FlowTryForInPrepare

/-!
Interleave descriptor lookup and body execution on a stable heap.
Each emit enters the body. If the completion does not continue the
loop, no later cursor step is taken. The evidence for a full walk
is used only to justify agreement with the list evaluator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryForInComposition
open Flow.Linear
open Values (Text)
open Objects.ForIn (still Cursor)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryLoop (Store Scope)
open TryLoopComposition (Atom Statement Represents build builds)
open TryForIn (Suite)
open ConcatScripts (Realm)
variable {s t : Store} {ctx : Setup} {b : Suite} {r : TryFlow.Result Atom}
  {scope : Scope} {xs : ThrowArray.Triple}

variable {H S V : Type}
abbrev Body (S V : Type) := Text → TryFlowComposition.Block S V

def walk (h : Objects.Heap H) (body : Body S V) :
    Nat → Cursor → V → Code S (List Text × TryFlow.Result V)
  | 0,_,_ => .blocked "for-in step bound"
  | n+1,c,v => fetch (Objects.ForIn.step h c) fun
    | .done => .done ([],.normal (some v))
    | .skip next => walk h body n next v
    | .emit k next =>
      (body k).bind fun out =>
        match TryLoop.carry v out with
        | none => .done ([k],TryLoop.discharge v out)
        | some x => (walk h body n next x).bind fun tail => .done (k::tail.1,tail.2)

def pack (out : TryForIn.Result S V) := ((out.keys,out.outcome.1),out.outcome.2)

variable {h : Objects.Heap H} {body : Body S V} {original : TryForIn.Body S V}
  {n : Nat} {c : Cursor} {keys : List Text} {v : V} {old new : S} {out : TryFlow.Result V}

theorem walk_eq (model : ∀ name, TryFlowComposition.Implements (body name) (original name))
    (ready : Objects.ForIn.run still n h c = some (keys,h)) (v s) :
    effect (walk h body n c v) s = (TryForIn.complete original keys v s).map pack := by
  induction n generalizing c keys v s with
  | zero => cases ready
  | succ n ih =>
    rw [walk,Flow.Linear.lookup]
    rw [Objects.ForIn.run] at ready
    obtain ⟨progress,first,tail⟩ := GeneratorMeta.unpack ready
    rw [first]
    cases progress with
    | done => cases tail;rfl
    | skip next => exact ih tail v s
    | emit k next =>
      change (do let (ks,t) ← Objects.ForIn.run still n h next
                 pure (k::ks,t)) = some (keys,h) at tail
      obtain ⟨⟨ks,t⟩,more,last⟩ := GeneratorMeta.unpack tail
      cases last
      dsimp only [Option.bind,Bind.bind]
      rw [sequence,model k s,TryForIn.complete]
      cases original k s with
      | none => rfl
      | some pair =>
        obtain ⟨r,u⟩ := pair
        dsimp only [Option.bind,Bind.bind]
        cases TryLoop.carry v r with
        | none => rfl
        | some x =>
          rw [sequence,ih more]
          dsimp only
          cases TryForIn.complete original ks x u <;> rfl

theorem walk_iff (model : ∀ name, TryFlowComposition.Implements (body name) (original name))
    (ready : Objects.ForIn.run still n h c = some (keys,h)) {visited : List Text} :
    Trace (walk h body n c v) old (visited,out) new ↔
      TryForIn.Visit h original c v old ⟨visited,out,new⟩ := by
  rw [Trace,trace_iff,walk_eq model ready,← TryForIn.visit_iff (Objects.ForIn.sound ready)]
  cases TryForIn.complete original keys v old with
  | none => constructor <;> intro bad <;> cases bad
  | some pair =>
    obtain ⟨ks,r,t⟩ := pair
    rw [Option.map_some,Option.some.injEq,Option.some.injEq]
    constructor <;> intro h <;> cases h <;> rfl

theorem early {key : Text} {next : Cursor} (emit : Objects.ForIn.step h c = some (.emit key next))
    (hit : Trace (body key) old out new) (stop : TryLoop.carry v out = none) :
    Trace (walk h body (n+1) c v) old ([key],TryLoop.discharge v out) new := by
  rw [walk,emit]
  refine bind_iff.mpr ⟨_,_,hit,?_⟩
  rw [stop]
  exact done_iff.mpr ⟨rfl,rfl⟩

end JsProof.Test262.TryForInComposition
