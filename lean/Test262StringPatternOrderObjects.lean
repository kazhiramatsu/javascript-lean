import Test262StringSplitObject
import Test262StringPatternLoan
import Test262GeneratorMetaRealm

/-! Build the ordinary arguments before the receiver declaration.
A replacement function expression, in contrast, is allocated only
after the replace method has been selected. Its free identifier
denotes an uninitialized-by-code trailing var binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringPatternOrder
open Objects
open StringScripts (World)
open StringSplitOrder (Entries Methods Loaded loaded load)
open StringPatternBorrow (initial)

inductive Second where
  | ordinary (entries : Entries)
  | closure (id : String)
  deriving Lean.ToExpr

inductive Supply where
  | bound (v : Objects.Value)
  | later (id : String)

structure PreparedArgs where
  search : ObjectId
  supply : Supply
  methods : Methods

def allocate (xs : Entries) (b : Second) : Option (PreparedArgs × World) := do
  let (.object i,h,fs) ← load initial [] (.object xs) | none
  match b with
  | .ordinary ys =>
    let (y,t,gs) ← load h fs (.object ys)
    return (⟨i,.bound y,gs⟩,t)
  | .closure id => return (⟨i,.later id,fs⟩,h)

inductive Allocated (xs : Entries) : Second → PreparedArgs → World → Prop where
  | ordinary : Loaded initial [] (.object xs) (.object i) h fs →
      Loaded h fs (.object ys) y t gs → Allocated xs (.ordinary ys) ⟨i,.bound y,gs⟩ t
  | closure {id : String} : Loaded initial [] (.object xs) (.object i) h fs →
      StringPattern.Uninitialized id → Allocated xs (.closure id) ⟨i,.later id,fs⟩ h

theorem allocated (ok : allocate xs b = some (a,t)) : Allocated xs b a t := by
  obtain ⟨⟨v,h,fs⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | object =>
    cases b with
    | closure id =>
      cases rest
      exact .closure (loaded first) (StringPattern.uninitialized id)
    | ordinary =>
      obtain ⟨⟨_,_,_⟩,second,done⟩ := Assign.bind_some_iff.mp rest
      cases done;exact .ordinary (loaded first) (loaded second)
  | _ => cases rest

def node := GeneratorMeta.fn RegExpIterator.functionPrototype "" 0

def extend (i : ObjectId) (fs : Methods) : Methods := (i,.give .undef) :: fs

def argument (h : World) (fs : Methods) : Supply → Objects.Value × World × Methods
  | .bound y => (y,h,fs)
  | .later _ =>
    let (i,t) := h.allocate node
    (.object i,t,extend i fs)

theorem returned (h : World) (i : ObjectId) (fs : Methods) (args : List Objects.Value) :
    (StringSplitOrder.ops (extend i fs)).conversion.callable h (.object i) = true ∧
    (StringSplitOrder.ops (extend i fs)).conversion.call h (.object i) .undef args =
      some (.normal .undef,h) := by
  have hit : StringSplitOrder.find (extend i fs) (.object i) = some (.give .undef) := by
    rw [StringSplitOrder.find,extend,List.find?_cons]
    dsimp only
    rw [show (i == i) = true from decide_eq_true rfl]
    rfl
  exact StringSplitOrder.called hit h .undef args

theorem fresh (h : World) (fs : Methods) (id : String) :
    ∃ i t, argument h fs (.later id) = (.object i,t,extend i fs) ∧
      h.node i = none ∧ t.node i = some node :=
  ⟨_,_,rfl,h.allocate_fresh node,h.node_allocate node⟩

end JsProof.Test262.StringPatternOrder
