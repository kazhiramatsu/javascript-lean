import Test262NumberText

/-!
ECMA-262 (2025) B.2.2.2–B.2.2.14. The tag and attribute are chosen
by the called intrinsic, independently of the assertion. The replacement
step works on code units, including isolated surrogates.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexHtml
open Values (Text)

structure Method where
  tag : String
  fieldName : Option String
  deriving Lean.ToExpr

def method : String → Option Method
  | "anchor" => some ⟨"a",some "name"⟩
  | "big" => some ⟨"big",none⟩
  | "blink" => some ⟨"blink",none⟩
  | "bold" => some ⟨"b",none⟩
  | "fixed" => some ⟨"tt",none⟩
  | "fontcolor" => some ⟨"font",some "color"⟩
  | "fontsize" => some ⟨"font",some "size"⟩
  | "italics" => some ⟨"i",none⟩
  | "link" => some ⟨"a",some "href"⟩
  | "small" => some ⟨"small",none⟩
  | "strike" => some ⟨"strike",none⟩
  | "sub" => some ⟨"sub",none⟩
  | "sup" => some ⟨"sup",none⟩
  | _ => none

def ascii (s : String) : Text := (bytes s).map Char.toNat

def replace (unit : Nat) : Text :=
  if unit = 34 then [38,113,117,111,116,59] else [unit]

def escape (value : Text) := value.flatMap replace

inductive Escaped : Text → Text → Prop where
  | empty : Escaped [] []
  | quote : Escaped s t → Escaped (34::s) (38::113::117::111::116::59::t)
  | copy : u ≠ 34 → Escaped s t → Escaped (u::s) (u::t)

theorem escaped_iff {s t} : Escaped s t ↔ escape s = t := by
  constructor
  · intro h
    induction h with
    | empty => rfl
    | quote _ ih => simp only [escape, List.flatMap_cons, replace, ite_true, List.cons_append,
        List.nil_append] at *; exact congrArg (fun r => 38::113::117::111::116::59::r) ih
    | copy ne _ ih =>
      change replace _ ++ escape _ = _
      rw [ih,replace,ite_eq_right ne]
      rfl
  · rintro rfl
    induction s with
    | nil => exact .empty
    | cons a s ih =>
      change Escaped _ (replace _ ++ escape _)
      by_cases h : a = 34
      · subst a
        exact .quote ih
      · rw [replace,ite_eq_right h]
        exact .copy h ih

theorem escaped_no_quote {s t} (h : Escaped s t) : 34 ∉ t := by
  induction h with
  | empty => simp
  | quote _ ih => simp [ih]
  | copy ne _ ih => simp [ih,Ne.symm ne]

theorem escaped_length (s : Text) :
    (escape s).length = s.length + 5 * s.count 34 := by
  letI : LawfulBEq Nat := {
    eq_of_beq := fun h => of_decide_eq_true h
    rfl := fun {_} => decide_eq_true rfl
  }
  induction s with
  | nil => rfl
  | cons a s ih =>
    change (replace a ++ escape s).length = _
    by_cases h : a = 34
    · subst a
      rw [List.length_append,ih]
      rw [List.length_cons,List.count_cons_self,Nat.mul_succ,Nat.succ_add]
      change 6 + _ = _
      rw [Nat.add_comm 6,← Nat.add_assoc]
    · rw [List.length_append,ih]
      rw [List.length_cons,List.count_cons_of_ne h,Nat.succ_add,replace,ite_eq_right h]
      exact Nat.one_add _

def markup (tag : String) (content : Text) (attr : Option (String × Text)) : Text :=
  let start := [60] ++ ascii tag
  let fields := match attr with
    | none => []
    | some (name,v) => [32] ++ ascii name ++ [61,34] ++ v ++ [34]
  start ++ fields ++ [62] ++ content ++ [60,47] ++ ascii tag ++ [62]

end JsProof.Test262.AnnexHtml
