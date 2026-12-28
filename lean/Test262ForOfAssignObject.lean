import Test262ForOfRead
import ObjectRules
import ObjectArrayCreate

/-!
Ordinary data-property replacement and creation, followed by a
read from the same receiver. A separate owned accessor throws with
one recorded argument and the original receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Target
abbrev Atom := Objects.Value
abbrev Field := Objects.Key

def key (name : String) : Field := .string (GeneratorMeta.ascii name)

def receiver : Atom := .object 0
def reason : Atom := .object 3

inductive Event where
  | outerNext
  | innerIterator
  | resolveAttr
  | innerNext
  | setter (fn : Objects.ObjectId) (receiver : Atom) (args : List Atom)
  | innerGetReturn
  | outerGetReturn
  | outerCallReturn
  deriving Lean.ToExpr, DecidableEq

structure State where
  trace : List Event := []
  visits : Nat := 0
  returns : Nat := 0
  deriving Lean.ToExpr, DecidableEq

def State.emit (s : State) (e : Event) := {s with trace := s.trace ++ [e]}

def world (o : Objects.Object) (s : State) : Objects.Heap State :=
  ⟨[o,{},{},{}],s⟩

def calls : Objects.Calls State :=
  fun f r args h => (.throwValue reason,{ h with extra := h.extra.emit (.setter f r args) })

def put (o : Objects.Object) (k : Field) (x : Atom) (s : State) :=
  Objects.set calls (world o s) 0 k x receiver 2

def base : Objects.Object := {prototype := some 1}

def accessor := base.put (key "attr") (.accessor none (some 2) true true)

theorem setter_effect (s : State) (x : Atom) :
    Objects.Set calls (world accessor s) 0 (key "attr") x receiver 2
      (.throwValue reason,world accessor (s.emit (.setter 2 receiver [x]))) :=
  ⟨some ⟨0,.accessor none (some 2) true true⟩,.own rfl rfl,.setter⟩

theorem setter_eval (s : State) (x : Atom) :
    put accessor (key "attr") x s =
      some (.throwValue reason,world accessor (s.emit (.setter 2 receiver [x]))) :=
  Objects.set_iff.mp (setter_effect ..)

def start (old : Option Atom) (k : Field) : Objects.Object :=
  match old with
  | none => base
  | some prev => base.put k (.fresh prev)

def fieldWrite (old : Option Atom) (k : Field) (x : Atom) : Option Atom := do
  let (.normal true,h) ← put (start old k) k x {} | none
  let (.normal y,_) ← Objects.get calls h 0 k receiver 2 | none
  pure y

theorem update (old : Option Atom) (k : Field) (v : Atom) :
    ∃ h, Objects.Set calls (world (start old k) {}) 0 k v receiver 2 (.normal true,h) ∧
      h.extra = {} ∧ Objects.Get calls h 0 k receiver 2 (.normal v,h) := by
  refine ⟨(world (start old k) {}).setNode 0 ((start old k).put k (.fresh v)),?_,rfl,?_⟩
  · cases old with
    | none =>
      exact ⟨none,.parent rfl rfl rfl (.missing rfl rfl rfl),.absent (.create rfl rfl rfl)⟩
    | some prev =>
      have hit : (start (some prev) k).own k = some (.fresh prev) := Objects.Object.own_put ..
      exact ⟨some ⟨0,.fresh prev⟩,.own rfl hit,.data (.replace rfl hit)⟩
  · exact ⟨some ⟨0,.fresh v⟩,.own rfl (Objects.Object.own_put ..),.data⟩

theorem field_exact (old k v) : fieldWrite old k v = some v := by
  obtain ⟨h,written,_,read⟩ := update old k v
  exact Objects.Assign.bind_some_iff.mpr ⟨_,Objects.set_iff.mp written,
    Objects.Assign.bind_some_iff.mpr ⟨_,Objects.get_iff.mp read,rfl⟩⟩

/-- The outer next result contains a fresh singleton array in the
destructuring case. The head obtains its first value without reaching
a done result, so its narrow iterator is still open on a failed Put. -/
theorem singleton (v : Atom) :
    ∃ o, Objects.Arrays.literal (some 1) [some v] = some o ∧
      Objects.Arrays.lengthOf o = some (1,true) ∧
      o.own (Objects.Assign.indexKey 0) = some (.fresh v) := by
  let o := Objects.Arrays.build (some 1) 1 [some v]
  exact ⟨o,rfl,Objects.Arrays.build_length _ _ (by decide),rfl⟩

end JsProof.Test262.ForOf.Target
