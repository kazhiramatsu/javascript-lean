import Test262StringLegacyDigits

/-!
A single assertion begins with a mandatory escaped decimal run and consumes its exact trailing quote, expected literal and optional diagnostic literal. The right operand and message use the ordinary strict-compatible literal reader. Complete assertions end with an explicit semicolon.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringLegacy
open Values (Text)
open GeneratorMeta (unpack repack)
open AnnexProperty (allowed permit)

abbrev Input := List Char

def readDigits : Input → Option (Digits × Input)
  | [] => none
  | '\''::cs => some ([],cs)
  | c::cs => do
    guard (digit c)
    let (ns,t) ← readDigits cs
    pure ((c.toNat-48)::ns,t)

inductive ReadDigits : Input → Digits → Input → Prop
  | stop : ReadDigits ('\''::cs) [] cs
  | next : digit c = true → ReadDigits cs ns t → ReadDigits (c::cs) ((c.toNat-48)::ns) t

theorem readDigits_iff : readDigits cs = some (ns,t) ↔ ReadDigits cs ns t := by
  constructor
  · intro ok
    induction cs generalizing ns with
    | nil => cases ok
    | cons c cs ih =>
      by_cases quote : c = '\''
      · subst c
        cases ok
        exact .stop
      · rw [readDigits.eq_3 _ _ quote] at ok
        obtain ⟨_,yes,ok⟩ := unpack ok
        obtain ⟨⟨digits,more⟩,rest,ok⟩ := unpack ok
        cases ok
        exact .next (allowed yes) (ih rest)
  · intro ok
    induction ok with
    | stop => rfl
    | @next c _ _ _ dec _ ih =>
      have ne : c ≠ '\'' := by intro eq;cases eq;cases dec
      rw [readDigits.eq_3 _ _ ne]
      exact repack (permit dec) (repack ih rfl)

structure Question where
  spelling : Digits
  rhs : Text
  message : Option Text
  deriving Lean.ToExpr

def stem := bytes "assert.sameValue('\\"

def skip : Input → Input → Option Input
  | [],t => some t
  | _::_,[] => none
  | c::cs,d::ds => if c = d then skip cs ds else none

theorem skip_iff : skip wanted input = some tail ↔ input = wanted ++ tail := by
  induction wanted generalizing input with
  | nil => exact ⟨fun h => Option.some.inj h,congrArg some⟩
  | cons c cs ih =>
    cases input with
    | nil => exact ⟨(fun bad => nomatch bad),(fun bad => nomatch bad)⟩
    | cons d ds =>
      rw [skip]
      constructor
      · intro ok
        split at ok
        next h => rw [h,ih.mp ok,List.cons_append]
        next => cases ok
      · intro eq
        rw [List.cons_append] at eq
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        rw [ite_eq_left rfl]
        exact ih.mpr rfl

def literal (cs : Input) : Option (Text × Input) :=
  match cs with
  | ','::' '::'\''::tail => Text.quoted '\'' tail
  | _ => none

def label : Input → Option (Option Text)
  | [')',';'] => some none
  | cs => do
    let (message,[')',';']) ← literal cs | none
    pure (some message)

def read (cs : Input) : Option Question := do
  let (digits,t) ← readDigits (← skip stem cs)
  let (right,t) ← literal t
  pure ⟨digits,right,← label t⟩

def checked (strict : Bool) (cs : Input) : Option Question := do
  let q ← read cs
  let s ← decode strict q.spelling
  guard (s = q.rhs)
  pure q

def Assertion (strict : Bool) (cs : Input) (q : Question) :=
  ∃ d t, cs = stem ++ d ∧ ReadDigits d q.spelling t ∧
    ∃ tail, literal t = some (q.rhs,tail) ∧ label tail = some q.message ∧
      Decoded strict q.spelling q.rhs

theorem checked_iff : checked strict cs = some q ↔ Assertion strict cs q := by
  constructor
  · intro ok
    obtain ⟨x,read,ok⟩ := unpack ok
    obtain ⟨s,decoded,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    cases ok
    rw [allowed same] at decoded
    obtain ⟨d,first,read⟩ := unpack read
    obtain ⟨⟨digits,t⟩,digitsOk,read⟩ := unpack read
    obtain ⟨⟨right,tail⟩,second,read⟩ := unpack read
    obtain ⟨m,last,read⟩ := unpack read
    cases read
    exact ⟨d,t,skip_iff.mp first,readDigits_iff.mp digitsOk,tail,second,last,decode_iff.mp decoded⟩
  · obtain ⟨digits,right,message⟩ := q
    rintro ⟨d,t,first,digitsOk,tail,second,last,decoded⟩
    have found : read cs = some ⟨digits,right,message⟩ :=
      repack (skip_iff.mpr first) (repack (readDigits_iff.mpr digitsOk)
        (repack second (repack last rfl)))
    exact repack found (repack (decode_iff.mpr decoded) (repack (permit rfl) rfl))

theorem Assertion.strict (ok : Assertion true cs q) :
    q.spelling = [0] ∧ q.rhs = [0] := by
  obtain ⟨_,_,_,_,_,_,_,decoded⟩ := ok
  exact strict_iff.mp (decode_iff.mpr decoded)

theorem Assertion.nonsilent (ok : Assertion false cs q) :
    ∃ u rest, q.rhs = u::rest ∧ u < 256 := by
  obtain ⟨_,_,_,_,_,_,_,decoded⟩ := ok
  generalize q.spelling = ns at decoded
  generalize q.rhs = rhs at decoded ⊢
  cases decoded with
  | escaped decimal _ rule =>
    rw [digits,List.all_cons,Bool.and_eq_true] at decimal
    exact ⟨_,_,rfl,rule.byte (of_decide_eq_true decimal.1)⟩

end JsProof.Test262.StringLegacy
