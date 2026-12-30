import ObjectRegExpBufferRun

/-! A capture-free fragment of the Unicode grammar. The escape case
uses the buffer proposal. Raw line terminators are admissible in a
constructor pattern. A Script literal is first scanned by RegExpScan.
The only supported class union spells out the four line terminators,
with CRLF tried first in the surrounding noncapturing alternative. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Objects.RegExpBuffer
open Values (Text Number)
open RegExpCore (Cursor Matcher Forward Before)
open RegExpDirections (Dir align Aligned)

def plain (c : Nat) := terminator c || decide (65 ≤ c ∧ c ≤ 90) ||
  decide (97 ≤ c ∧ c ≤ 122) || decide (48 ≤ c ∧ c ≤ 57)

def groupEnd : Text :=
  (bytes "(?:\\r\\n|[\\n\\r\\u2028\\u2029])").map Char.toNat

def strip : Text → Text → Option Text
  | [],cs => some cs
  | x::xs,y::ys => if x = y then strip xs ys else none
  | _,_ => none

theorem strip_iff {xs ys zs : Text} : strip xs ys = some zs ↔ ys = xs ++ zs := by
  induction xs generalizing ys with
  | nil => exact ⟨Option.some.inj,congrArg some⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨(fun h => nomatch h),fun h => nomatch h⟩
    | cons y ys =>
      rw [strip,List.cons_append]
      constructor
      · split
        next same => intro found;rw [same,ih.mp found]
        next => intro no;cases no
      · intro same
        obtain ⟨rfl,rfl⟩ := List.cons.inj same
        rw [ite_eq_left rfl]
        exact ih.mpr rfl

def atomic : Text → Option (Piece × Text)
  | 92 :: 114 :: cs => some (.one 13,cs)
  | 92 :: 110 :: cs => some (.one 10,cs)
  | 92 :: letter :: cs => (symbol letter).map fun a => (.buffer a,cs)
  | 36 :: cs => some (.finish,cs)
  | 91 :: 94 :: 93 :: cs => some (.any,cs)
  | 40 :: cs => (strip groupEnd (40 :: cs)).map fun t =>
    (.alt (.seq (.one 13) (.one 10)) .line,t)
  | c :: cs => if plain c then some (.one c,cs) else none
  | [] => none

def introLook : Text → Option (Dir × Bool × Text)
  | 40 :: 63 :: 61 :: cs => some (.forward,true,cs)
  | 40 :: 63 :: 33 :: cs => some (.forward,false,cs)
  | 40 :: 63 :: 60 :: 61 :: cs => some (.backward,true,cs)
  | 40 :: 63 :: 60 :: 33 :: cs => some (.backward,false,cs)
  | _ => none

def pieces : Nat → Bool → Text → Option (Piece × Text)
  | 0,_,_ => none
  | _+1,false,[] => some (.empty,[])
  | _+1,true,41 :: rest => some (.empty,rest)
  | n+1,inside,cs => do
    let (p,more) ← match introLook cs with
      | some (way,pos,t) => (pieces n true t).map fun r => (Piece.look way pos r.1,r.2)
      | none => atomic cs
    let (q,rest) ← pieces n inside more
    return (.seq p q,rest)

def Piece.first : Piece → Option Anchor
  | .buffer a => some a
  | .seq x y | .alt x y => x.first.or y.first
  | .look _ _ x => x.first
  | _ => none

def decode (s f : Text) : Option Rule := do
  if unicode f && !f.contains 105 && !f.contains 100 then
    let some (p,[]) := pieces (s.length+1) false s | none
    let some _ := p.first | none
    return ⟨p,f.contains 103,f.contains 121,f.contains 109⟩
  else none

structure Decoded (s f : Text) (p : Rule) : Prop where
  flags : Unicode f
  supported : f.contains 105 = false ∧ f.contains 100 = false
  grammar : pieces (s.length+1) false s = some (p.body,[])
  anchor : ∃ a, p.body.first = some a ∧
    RegExpStrict.Violation ['\\',a.letter] (.legacy true .identityEscape)
  bits : p.global = f.contains 103 ∧ p.sticky = f.contains 121 ∧ p.multi = f.contains 109
  matcher : ∀ input d, Forward (compile input p.multi d p.body)

theorem decoded {s f p} (ok : decode s f = some p) : Decoded s f p := by
  unfold decode at ok
  split at ok
  next flags =>
    obtain ⟨ym,ds⟩ := Bool.and_eq_true_iff.mp flags
    obtain ⟨yes,ic⟩ := Bool.and_eq_true_iff.mp ym
    split at ok
    next body hits =>
      split at ok
      next a hit =>
        cases ok
        refine ⟨unicode_sound yes,⟨?_,?_⟩,hits,⟨a,hit,baseline a⟩,⟨rfl,rfl,rfl⟩,
          fun _ _ => advancing _ _ _ _⟩
        · cases eq : f.contains 105 <;> first | rfl | rw [eq] at ic;cases ic
        · cases eq : f.contains 100 <;> first | rfl | rw [eq] at ds;cases ds
      next => cases ok
    next => cases ok
  next => cases ok

end JsProof.Objects.RegExpBuffer
