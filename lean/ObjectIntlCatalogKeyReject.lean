import ObjectIntlCatalogKeyNumber

/-!
Evaluate the message before each thunk. Complete ToString before
checking the six exact spellings and allocating a fresh RangeError
with the intrinsic prototype. Earlier throws remain in memory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue.Keys
open Values (Text)
open Options (ascii)

inductive Input where
  | raw (text : Text)
  | atom (value : Atom)
  deriving Repr, Lean.ToExpr

def Input.value : Input → Value
  | .raw x => .primitive (.text x)
  | .atom a => a.value

def Input.key : Input → Text
  | .raw x => x
  | .atom a => a.spelling

def invalid : Input → Bool
  | .raw x => Strings.allowed x && Strings.allowed (ascii "key: " ++ x) && (parseKind x).isNone
  | .atom _ => true

def range : Object := {prototype:=some 13}
def error (h : Memory) := Value.object h.nodes.length

def reject (h : Memory) (v : Value) : Option (Outcome Unit Kind) := do
  let converted ← Strings.toText ops h v
  converted.bind fun s t => match parseKind s with
    | none => some (.throwValue (error t),(t.allocate range).2)
    | some k => some (.normal k,t)

theorem unlisted {x} (bad : parseKind x = none) (k : Kind) : x ≠ ascii k.name := by
  intro eq
  subst x
  have found : parseKind (ascii k.name) = some k := by cases k <;> kernel_rfl
  rw [found] at bad
  cases bad

structure Rejected (h : Memory) (x : Input) (u : Memory) : Prop where
  diagnostic : appends h x.value x.key
  converted : asText h x.value (.normal x.key,h)
  unknown : ∀ k : Kind, x.key ≠ ascii k.name
  abrupt : reject h x.value = some (.throwValue (error h),u)
  fresh : h.node h.nodes.length = none
  rangeError : u.node h.nodes.length = some range
  next : u = (h.allocate range).2

theorem rejected {x : Input} (ok : invalid x = true) (os : List Object) :
    Rejected (withTail os) x (withTail (os ++ [range])) := by
  have facts : appends (withTail os) x.value x.key ∧
      asText (withTail os) x.value (.normal x.key,withTail os) ∧ parseKind x.key = none := by
    cases x with
    | atom a => exact ⟨appended a os,.value (key a os) (primitive a),overlooked a⟩
    | raw s =>
      rw [invalid,Bool.and_eq_true,Bool.and_eq_true] at ok
      have text : codec.asText (.primitive (.text s)) = some (.normal s) := by
        change (if Strings.allowed s then some (Completion.normal s) else none) = _
        rw [ite_eq_left ok.1.1]
      exact ⟨⟨_,rfl,text,ok.1.2⟩,.value (x:=.primitive (.text s)) rfl text,
        Option.isNone_iff_eq_none.mp ok.2⟩
  obtain ⟨msg,conv,bad⟩ := facts
  have ran : Strings.toText ops (withTail os) x.value = some (.normal x.key,withTail os) :=
    Strings.coerce_iff.mpr conv
  refine ⟨msg,conv,unlisted bad,?_,Heap.allocate_fresh _ range,
    Heap.node_allocate (withTail os) range,rfl⟩
  rw [reject,ran]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [bad]
  rfl

inductive Run : Memory → List Input → Memory → Prop where
  | done : Run h [] h
  | step : Rejected h x u → Run u xs t → Run h (x::xs) t

theorem run {xs : List Input} (ok : xs.all invalid = true) (os : List Object) :
    ∃ t, Run (withTail os) xs t := by
  induction xs generalizing os with
  | nil => exact ⟨_,.done⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨_,steps⟩ := ih ok.2 (os ++ [range])
    exact ⟨_,.step (rejected ok.1 os) steps⟩

end JsProof.Objects.Intl.Catalogue.Keys
