import Test262SmClassArrowSetup

/-!
Sequence both assertion operands in their actual order and distinguish class expression completion from the undefined returned by assert.sameValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassArrow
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

def finish (s : Activation) := Classes.Derived.finish s.frame.self .normal

def observed (p : Program) :=
  match p.site with
  | .inside => read (read (complete p))
  | _ => read (complete p)

def checked (p : Program) :=
  let v := Value.object (result p)
  {(observed p) with frame:=(observed p).frame.note (.same v v)}

def completion (p : Program) : V :=
  match p.site with
  | .escape _ => .undef
  | _ => .object (result p)

-- The first compare reads the arrow before the direct this operand.
-- The shared compare calls super through its left operand, then reads
-- the second closure. In the third compare, construction has returned
-- to Script code before the outer binding is read.
inductive Compared (p : Program) : Site → Prop where
  | localRead :
    Invoked bindNow (reader p).1 (complete p) (.normal (.object (result p))) (read (complete p)) →
    execute .read (read (complete p)) = (.normal (.object (result p)),observed p) →
    finish (checked p) = .object (result p) →
    completion p = .object (result p) →
    Compared p .inside
  | shared {y c} :
    constructor p = some c →
    Invoked bindNow c (active p) (.normal (.object (result p))) (complete p) →
    Invoked bindNow (reader p).1 (complete p) (.normal (.object (result p))) (observed p) →
    finish (checked p) = .object (result p) →
    completion p = .object (result p) →
    Compared p (.shared y)
  | escape {k} :
    finish (complete p) = .object (result p) →
    Invoked bindNow (reader p).1 (complete p) (.normal (.object (result p))) (observed p) →
    completion p = .undef →
    Compared p (.escape k)

theorem Saved.compared {p} (ok : Saved p) : Compared p p.site := by
  have built := ok.constructed
  have same := late built.retained ok.readerCode built.boundThis bindNow
  have again : (read (complete p)).frame.self = some (result p) := built.boundThis
  have final : (checked p).frame.self = some (result p) := by
    cases p with
    | mk x site => cases site <;> exact built.boundThis
  have finished : finish (checked p) = .object (result p) := by
    rw [finish,final];rfl
  cases p with
  | mk x site =>
    cases site with
    | inside => exact .localRead same (SmClassEval.after again).2.1 finished rfl
    | shared y => exact .shared rfl (built.dispatch _ rfl) same finished rfl
    | escape k =>
      refine .escape ?_ same rfl
      rw [finish,built.boundThis];rfl

-- An executable verification path also checks that the actual invocation
-- returned an object with the very same identity in the underlying heap.
def check (p : Program) : Bool :=
  match Invoke p with
  | (.normal v,t) =>
    match call bindNow (reader p).1 t with
    | (.normal w,_) => Properties.same v w
    | _ => false
  | _ => false

theorem Saved.checks {p} (ok : Saved p) : check p = true := by
  have built := ok.constructed
  have read := late built.retained ok.readerCode built.boundThis bindNow
  rw [check,built.returned]
  dsimp only
  rw [read.called]
  exact (Properties.same_iff _ _).mpr rfl

end JsProof.Test262.SmClassArrow
