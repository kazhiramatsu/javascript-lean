import ObjectIntlTransformNecessary

/-!
The specialized positive grammar uses separated field keys. Preserve
input positions by reconstructing the complete split. Neither the optional
script nor the optional region can consume an arbitrary two-unit subtag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Transform
open Values (Text)
open TagOrder (Parts Keyword span separated guarded)
open LanguageId (Entry)
open LocaleOptions (typePart variants Variants)

def fields : Nat → Parts → Option (List Keyword)
  | _,[] => some []
  | 0,_ => none
  | n+1,k::xs => do
    guard (key k)
    let (values,rest) := span typePart xs
    guard (values ≠ [])
    let more ← fields n rest
    guard (!Canonical.admitted k (more.map Keyword.name))
    return ⟨k,values⟩::more

inductive Fields : Parts → List Keyword → Prop where
  | done : Fields [] []
  | next : key k = true → values ≠ [] → TagOrder.Segment typePart xs values remaining →
      Fields remaining rest → k ∉ rest.map Keyword.name →
      Fields (k::xs) (⟨k,values⟩::rest)

theorem fields_ok {n xs result} (ok : fields n xs = some result) : Fields xs result := by
  induction n generalizing xs result with
  | zero => cases xs <;> cases ok; exact .done
  | succ n ih =>
    cases xs with
    | nil => cases ok; exact .done
    | cons k xs =>
      rw [fields] at ok
      obtain ⟨iskey,body⟩ := guarded ok
      obtain ⟨present,after⟩ := guarded body
      obtain ⟨more,read,final⟩ := Assign.bind_some_iff.mp after
      obtain ⟨valid,eq⟩ := guarded final
      cases eq
      refine .next iskey present (separated ..) (ih read) ?_
      intro seen
      rw [Canonical.admits_iff.mpr seen] at valid
      cases valid

theorem Fields.join {xs result} (h : Fields xs result) :
    result.flatMap Keyword.words = xs := by
  induction h with
  | done => rfl
  | next _ _ split _ _ ih =>
    rw [List.flatMap_cons,ih,Keyword.words,List.cons_append,split.join]

theorem Fields.first {xs result} (h : Fields xs result) :
    xs = [] ∨ First .separated xs := by
  cases h with
  | done => exact .inl rfl
  | @next k values xs tail rest iskey some split _ _ =>
    have valid := split.valid
    have joined := split.join
    cases values with
    | nil => exact False.elim (some rfl)
    | cons v vs =>
      rw [List.all_cons,Bool.and_eq_true] at valid
      rw [← joined]
      exact .inr (.field iskey valid.1)

def extract : Parts → Option Entry × Parts
  | [] => (none,[])
  | l::xs =>
    if Language.language l then
      let (script,rest) := LanguageId.separate Language.script xs
      let (region,after) := LanguageId.separate Language.region rest
      let (vs,result) := span Language.variant after
      (some ⟨l,script,region,vs⟩,result)
    else (none,l::xs)

def leading : Option Entry → Parts
  | none => []
  | some e => e.language::e.subtags

def allowed (x : Option Entry) :=
  x.all fun e => variants [] e.tail

structure Root (x : Entry) : Prop where
  language : Language.language x.language = true
  script : x.script.all Language.script = true
  region : x.region.all Language.region = true
  variants : Variants [] x.tail

theorem extracted (xs : Parts) :
    leading (extract xs).1 ++ (extract xs).2 = xs := by
  cases xs with
  | nil => rfl
  | cons l xs =>
    rw [extract]
    split
    next =>
      dsimp only [leading,Entry.subtags]
      rw [List.cons_append,List.append_assoc,List.append_assoc,
        (separated Language.variant _).join,LanguageId.split,LanguageId.split]
    next => rfl

theorem optional (p : Text → Bool) (xs : Parts) : (LanguageId.separate p xs).1.all p = true := by
  cases xs with
  | nil => rfl
  | cons v vs =>
    rw [LanguageId.separate]
    split
    next yes => exact yes
    next => rfl

theorem root {xs : Parts} {r : Entry} (body : (extract xs).1 = some r)
    (ok : allowed (extract xs).1 = true) : Root r := by
  rw [body,allowed] at ok
  have vs := LocaleOptions.variants_iff.mp (show variants [] r.tail = true from ok)
  cases xs with
  | nil => cases body
  | cons l xs =>
    rw [extract] at body
    split at body
    next good =>
      cases body
      exact ⟨good,optional ..,optional ..,vs⟩
    next => cases body

end JsProof.Objects.Intl.Transform
