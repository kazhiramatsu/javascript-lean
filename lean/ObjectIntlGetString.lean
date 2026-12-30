import ObjectIntlOptionData
import ObjectStringConversion

/-!
ECMA-402 §9.2.11 GetOption for finite string choices. The lack of a
default for DisplayNames.type is checked by the constructor. Non-string
fields and unsupported services have no conversion rule in this fragment.
Membership compares complete UTF-16 sequences.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options
open Values (Text)

def memberChoices (s : Service) (k : Key) : Option (List String) :=
  if k = field "localeMatcher" ∧ s ≠ .locale then some ["lookup","best fit"]
  else match s with
  | .display =>
    if k = field "type" then some ["language","region","script","currency","calendar","dateTimeField"]
    else if k = field "style" then some ["narrow","short","long"]
    else if k = field "fallback" then some ["code","none"]
    else if k = field "languageDisplay" then some ["dialect","standard"]
    else none
  | .segmenter =>
    if k = field "granularity" then some ["grapheme","word","sentence"] else none
  | .list =>
    if k = field "type" then some ["conjunction","disjunction","unit"]
    else if k = field "style" then some ["long","short","narrow"] else none
  | .relative =>
    if k = field "style" then some ["long","short","narrow"]
    else if k = field "numeric" then some ["always","auto"] else none
  | _ => none

def admitted (s : Service) (x : Getter) :=
  (memberChoices s x.name).isSome && x.newEntry && x.reached s (keys s)

inductive Decision where
  | accepted (text : Text)
  | rangeError
  deriving Repr, Lean.ToExpr, DecidableEq

def validate (choices : List String) (v : Text) :=
  if choices.any (fun c => decide (ascii c = v)) then Decision.accepted v else .rangeError

theorem rejected {choices v} (bad : validate choices v = .rangeError) :
    ∀ c ∈ choices, ascii c ≠ v := by
  unfold validate at bad
  split at bad
  · cases bad
  next absent =>
    intro c mem eq
    apply absent
    clear bad absent
    induction mem with
    | head => rw [List.any_cons,Bool.or_eq_true]; exact .inl (decide_eq_true eq)
    | tail _ _ ih =>
      rw [List.any_cons,Bool.or_eq_true]
      exact .inr ih

variable {S : Type}

/-- A present, non-undefined option. Undefined takes a different
    GetOption branch and cannot witness either conversion or rejection. -/
def convert (ops : Strings.Ops S) (choices : List String) (v : Value) (h : Heap S) :
    Option (Outcome S Decision) := do
  guard (v ≠ .undef)
  let text ← Strings.toText ops h v
  return text.map (validate choices)

def getString (s : Service) (target : Key) (ops : Strings.Ops S)
    (call : Calls S) (i : ObjectId) (h : Heap S) : Option (Outcome S Decision) := do
  let choices ← memberChoices s target
  select s call i target (convert ops choices) (keys s) h

variable {s : Service} {x : Getter} {i : ObjectId} {o : Object} {v : Value}
  {h : Heap S} {ops : Strings.Ops S} {c : Completion Text} {t : Heap S}

theorem selected (ok : admitted s x = true) (call : Calls S)
    (bag : h.node i = some o) (d : Data x o v) (quiet : h.node 0 = some {})
    (present : v ≠ .undef)
    (converted : Strings.Coerced ops h v .string ops.codec.asText (c,t)) :
    ∃ choices, memberChoices s x.name = some choices ∧
      ReadTo s call h i x.name v (keys s) ∧
      getString s x.name ops call i h = some (c.map (validate choices),t) := by
  rw [admitted,Bool.and_eq_true,Bool.and_eq_true] at ok
  have seen := d.read bag quiet ok.2 call
  cases e : memberChoices s x.name with
  | none =>
    have choices := ok.1.1
    rw [e] at choices
    cases choices
  | some choices =>
    refine ⟨choices,rfl,seen,?_⟩
    rw [getString,e]
    change select s call i x.name (convert ops choices) (keys s) h = _
    rw [seen.select_eq,convert,guard,ite_eq_left present]
    have text : Strings.toText ops h v = some (c,t) := Strings.coerce_iff.mpr converted
    rw [text]
    rfl

end JsProof.Objects.Intl.Options
