import Test262RegExpTextArrow
import Test262RegExpTextCall

/-! An arrow argument allocates a new function after the regexp literal.
Intercept only that function identity in IsCallable and Call. Dynamic
exec and all other ordinary calls retain the original dispatch. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextReplace
open Objects
open StringScripts (State World)
open Values (Text)
open RegExpBorrowedText (Call)
open RegExpTextArrow (Arrow invoke)
open RegExpIterator (functionPrototype)

def node := GeneratorMeta.fn functionPrototype "" 2

abbrev Ops := Objects.RegExpMatches.Ops State

def extend (old : Ops) (i : ObjectId) (a : Arrow) : Ops :=
  let base := old.exec.strings.conversion
  {old with
    exec.strings.conversion.callable := fun h f =>
      if f = .object i then decide (h.node i = some node) else base.callable h f
    exec.strings.conversion.call := fun h f self args =>
      if f = .object i then
        if h.node i = some node then invoke a h self args else none
      else base.call h f self args}

theorem callable (old : Ops) (a : Arrow) (present : h.node i = some node) :
    RegExpReplace.callable (extend old i a) h (.object i) = true := by
  change (if (Objects.Value.object i) = .object i then decide (h.node i = some node)
    else _) = true
  rw [ite_eq_left rfl,decide_eq_true present]

theorem invoked (old : Ops) (a : Arrow) (present : h.node i = some node) :
    (extend old i a).exec.strings.conversion.call h (.object i) self args =
      invoke a h self args := by
  dsimp only [extend]
  rw [ite_eq_left rfl,ite_eq_left present]

theorem fallback (old : Ops) (a : Arrow) (h : World) (other : f ≠ .object i) :
    RegExpReplace.callable (extend old i a) h f = RegExpReplace.callable old h f ∧
    ∀ self args, (extend old i a).exec.strings.conversion.call h f self args =
      old.exec.strings.conversion.call h f self args := by
  dsimp only [RegExpReplace.callable,extend]
  exact ⟨ite_eq_right other,fun _ _ => ite_eq_right other⟩

/-- With no captures the protocol itself supplies the matched string,
UTF-16 position and entire source, regardless of the arrow's two formals. -/
theorem arguments (old : Ops) (a : Arrow) (present : h.node i = some node)
    (m : RegExpReplace.Material) (captures : m.captures = []) (groups : m.groups = .undef)
    (s : Text) :
    (extend old i a).exec.strings.conversion.call h (.object i) .undef
      (RegExpReplace.parameters s m) =
    invoke a h .undef [.primitive (.text m.matched),.primitive (.number (.ofNat m.position)),
      .primitive (.text s)] := by
  rw [invoked old a present,RegExpReplace.parameters]
  dsimp only
  rw [captures,ite_eq_left groups]
  rfl

inductive Argument where
  | text (s : Text)
  | arrow (a : Arrow)
  deriving Lean.ToExpr

def load (x : Call) (h : World) : Argument → Ops × Objects.Value × World
  | .text s => (x.ops,.primitive (.text s),h)
  | .arrow a =>
    let (i,t) := h.allocate node
    (extend x.ops i a,.object i,t)

inductive Loaded (x : Call) (h : World) : Argument → Ops → Objects.Value → World → Prop where
  | text : Loaded x h (.text s) x.ops (.primitive (.text s)) h
  | arrow : h.allocate node = (i,t) → h.node i = none → t.node i = some node →
      RegExpReplace.callable (extend x.ops i a) t (.object i) = true →
      Loaded x h (.arrow a) (extend x.ops i a) (.object i) t

theorem loaded (x : Call) (h : World) (arg : Argument) :
    let (ops,value,t) := load x h arg
    Loaded x h arg ops value t := by
  cases arg with
  | text => exact .text
  | arrow a =>
    have here := h.node_allocate node
    exact .arrow rfl (h.allocate_fresh node) here (callable x.ops a here)

end JsProof.Test262.RegExpTextReplace
