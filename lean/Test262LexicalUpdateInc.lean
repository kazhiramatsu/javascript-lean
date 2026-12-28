import Test262LexicalInitAfter
import Test262NumericText

/-!
Postfix ++ resolves, gets, converts and adds before SetMutableBinding. An immutable write retains the exact old store and throws in either strictness. The former numeric operand is returned only on successful mutable writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalUpdate
open LexicalInit (Site Store Chain access bind reserve initialized install)
open ForOf.Lexical (Atom num)
open GeneratorMeta (unpack repack)
open Values (Number)

def numeric : Atom → Option Number
  | .primitive (.number n) => some n
  | .primitive (.text s) => NumericText.toNumber s
  | _ => none

def post (strict : Bool) (env : Chain) (s : Store) : Option LexicalInit.Outcome := do
  let (r,t) ← access strict env .read s
  match r with
  | .error fault => pure (.error fault,t)
  | .ok x => do
    let n ← numeric x
    let next ← LexicalInit.plusOne (.primitive (.number n))
    let (out,u) ← access strict env (.write next) t
    match out with
    | .error fault => pure (.error fault,u)
    | .ok _ => pure (.ok (.primitive (.number n)),u)

def active (i : Site) (fixed : Bool) (v : Atom) (s : Store) :=
  initialized i fixed v (reserve i fixed s)

def Computes (v : Atom) :=
  ∃ old next, numeric v = some old ∧ LexicalInit.plusOne (.primitive (.number old)) = some next

theorem mutable {i old v x} (env : Chain) (s : Store) (strict : Bool)
    (coerced : numeric v = some old) (added : LexicalInit.plusOne (.primitive (.number old)) = some x) :
    let start := active i false v s
    post strict (bind i false env) start =
      some (.ok (.primitive (.number old)),initialized i false x start) := by
  have read := LexicalInit.ready (env := bind i false env) (i := i) rfl
    (LexicalInit.own i false v (reserve i false s)) strict
  have write := LexicalInit.set_let (env := bind i false env) (i := i) rfl
    (LexicalInit.own i false v (reserve i false s)) strict x
  exact repack read (repack coerced (repack added (repack write rfl)))

theorem immutable (i : Site) (env : Chain) (s : Store) (strict : Bool) (v : Atom) :
    let start := active i true v s
    post strict (bind i true env) start = some (.error (.immutable i),start) ↔ Computes v := by
  have read := LexicalInit.ready (env := bind i true env) (i := i) rfl
    (LexicalInit.own i true v (reserve i true s)) strict
  constructor
  · intro h
    obtain ⟨_,found,h⟩ := unpack h
    cases Option.some.inj (found.symm.trans read)
    obtain ⟨n,num,h⟩ := unpack h
    obtain ⟨x,add,_⟩ := unpack h
    exact ⟨n,x,num,add⟩
  · rintro ⟨n,x,num,add⟩
    have write := LexicalInit.set_const (env := bind i true env) (i := i) rfl
      (LexicalInit.own i true v (reserve i true s)) strict x
    exact repack read (repack num (repack add (repack write rfl)))

theorem zero_key : numeric (.primitive (.text [48])) = some (.ofNat 0) := by kernel_rfl

theorem zero_plus : LexicalInit.plusOne (num 0) = some (num 1) := by kernel_rfl

theorem zero_ready : Computes (.primitive (.text [48])) :=
  ⟨.ofNat 0,num 1,zero_key,zero_plus⟩

theorem one_ready : Computes (num 1) :=
  ⟨.ofNat 1,num 2,rfl,LexicalInit.one_plus⟩

theorem assigned (i : Site) (env : Chain) (s : Store) (strict : Bool) (v : Atom)
    (ok : Computes v) :
    install i v (reserve i true s) = some (active i true v s) ∧
    post strict (bind i true env) (active i true v s) =
      some (.error (.immutable i),active i true v s) ∧
    (∀ j, i ≠ j → LexicalInit.lookup j (active i true v s) = LexicalInit.lookup j s) :=
  ⟨(LexicalInit.once i true v v s).1,(immutable i env s strict v).mpr ok,
    fun _ diff => LexicalInit.outer_unchanged diff true v s⟩

end JsProof.Test262.LexicalUpdate
