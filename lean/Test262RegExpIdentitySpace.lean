import Test262RegExpParse
import ObjectAssignPlan
import Test262GeneratorMetaSyntax

/-! In non-Unicode mode U+0020 is permitted as IdentityEscape.
Its CharacterValue is that of a literal space. Consume other escape
pairs together so that the second backslash of an escaped backslash
is never mistaken for the start of another escape. No spelling or
source-text display is observable in these match scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpIdentitySpace
open RegExpSyntax (Chars Literal)

def cook : Chars → Option Chars
  | [] => some []
  | c::cs => do
    if c = '\\' then
      let d::rest := cs | none
      let tail ← cook rest
      return if d = ' ' then d::tail else c::d::tail
    else return c::(← cook cs)

theorem cook_head (c : Char) (cs : Chars) :
    cook (c::cs) = (if c = '\\' then
      match cs with
      | [] => none
      | d::rest => do
        let tail ← cook rest
        return if d = ' ' then d::tail else c::d::tail
      else do return c::(← cook cs)) := by cases cs <;> rfl

inductive Cooked : Chars → Chars → Prop where
  | nil : Cooked [] []
  | char : c ≠ '\\' → Cooked cs out → Cooked (c::cs) (c::out)
  | space : Cooked cs out → Cooked ('\\'::' '::cs) (' '::out)
  | escaped : d ≠ ' ' → Cooked cs out → Cooked ('\\'::d::cs) ('\\'::d::out)

theorem cooked {xs ys} (ok : cook xs = some ys) : Cooked xs ys := by
  match xs with
  | [] => cases ok;exact .nil
  | c::cs =>
    rw [cook_head] at ok
    by_cases slash : c = '\\'
    · subst c
      rw [ite_eq_left rfl] at ok
      cases cs with
      | nil => cases ok
      | cons d rest =>
        obtain ⟨out,hit,ok⟩ := Objects.Assign.bind_some_iff.mp ok
        cases ok
        by_cases space : d = ' '
        · subst d
          exact .space (cooked hit)
        · rw [ite_eq_right space]
          exact .escaped space (cooked hit)
    · rw [ite_eq_right slash] at ok
      obtain ⟨out,hit,ok⟩ := Objects.Assign.bind_some_iff.mp ok
      cases ok;exact .char slash (cooked hit)
termination_by structural xs

theorem Cooked.ran (ok : Cooked xs ys) : cook xs = some ys := by
  induction ok with
  | nil => rfl
  | char other _ ih => rw [cook_head,ite_eq_right other,ih];rfl
  | space _ ih => rw [cook_head,ite_eq_left rfl];change (cook _ >>= _) = _;rw [ih];rfl
  | escaped ne _ ih =>
    rw [cook_head,ite_eq_left rfl]
    change (cook _ >>= _) = _
    rw [ih]
    dsimp only [Bind.bind,Option.bind]
    rw [ite_eq_right ne];rfl

theorem pairs : cook ['\\','\\',' '] = some ['\\','\\',' '] ∧
    cook ['\\',' '] = some [' '] ∧ cook ['\\'] = none := ⟨rfl,rfl,rfl⟩

def parse (body flags : Chars) : Option Literal := do
  guard (RegExpSyntax.flags flags && !body.isEmpty && body.length ≤ 512)
  let cs ← cook body
  let (p,n,[]) ← RegExpSyntax.expression (flags.contains 's') cs.length .empty 0 cs | none
  guard (decide (n = p.slots.length))
  return ⟨⟨p,n,flags.contains 'g',flags.contains 'y',flags.contains 'i'⟩,flags.map Char.toNat⟩

theorem parsed (ok : parse body flags = some r) :
    RegExpSyntax.flags flags = true ∧
    ∃ cs, Cooked body cs ∧ RegExpSyntax.expression (flags.contains 's') cs.length .empty 0 cs =
      some (r.code.pattern,r.code.captures,[]) ∧ r.flags = flags.map Char.toNat := by
  obtain ⟨_,good,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨cs,hit,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,_,xs⟩,syntaxOk,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  cases xs with
  | cons => cases ok
  | nil =>
    obtain ⟨_,_,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    cases ok
    have h := GeneratorMeta.guarded good
    rw [Bool.and_eq_true,Bool.and_eq_true] at h
    exact ⟨h.1.1,_,cooked hit,syntaxOk,rfl⟩

def literal (name : String) : Option Literal := do
  let '/'::xs := bytes name | none
  let body := xs.takeWhile (fun c => c != '/')
  let '/'::flags := xs.dropWhile (fun c => c != '/') | none
  parse body flags

end JsProof.Test262.RegExpIdentitySpace
