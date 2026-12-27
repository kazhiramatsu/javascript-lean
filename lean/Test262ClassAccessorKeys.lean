import Test262ClassAccessorKeysFrame

/-!
Closed Script replay. Computed keys can be evaluated by two assignments,
two generator resumptions, or membership tests in separate for loops.
Only normal reference operations and successful assertions are admitted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassAccessorKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open ClassStatic (StateAfter)
open JsProof.Test262.Runtime (Lexeme)

def initial (keys : Keys) : World :=
  let h := put ClassShape.realm keys.slot .undef
  match keys with
  | .concat decl .. =>
    let h := put h "_" .undef
    if decl then h else put h "C" .undef
  | _ => put h "C" .undef

def finish (p : Program) (s : Stage) : Option World := do
  let t ← observe p s false
  assign p (s.change t)

def Finished (p : Program) (s : Stage) (h : World) :=
  Observed p s false s.heap ∧ Assigned p s h

theorem finish_iff {p : Program} {s : Stage} {h : World} :
    finish p s = some h ↔ Finished p s h := by
  constructor
  · intro ok
    obtain ⟨_,read,write⟩ := unpack ok
    have seen := observed_iff.mp read
    have heap := seen.immediate.1
    rw [heap] at seen write
    exact ⟨seen,assigned_iff.mp write⟩
  · rintro ⟨read,write⟩
    exact repack (observed_iff.mpr read) (assigned_iff.mpr write)

def Program.run (_ : Bool) (p : Program) : Option World := do
  let h := initial p.keys
  match p.keys with
  | .concat _ x y =>
    finish p (← joined x y p.getter.shared p.setter h)
  | .yielded decl x y =>
    finish p (← Driver.run ⟨decl,p.getter.shared,p.setter⟩ h x y)
  | .loop x y => loops p h x y
def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true

def Passed (_ : Bool) (p : Program) (t : World) : Prop :=
  let h := initial p.keys
  match p.keys with
  | .concat _ x y => ∃ s, Joined x y p.getter.shared p.setter h s ∧ Finished p s t
  | .yielded decl x y =>
    ∃ s, Generated ⟨decl,p.getter.shared,p.setter⟩ h x y s ∧ Finished p s t
  | .loop x y => Loops p h x y t

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  unfold Program.run Passed
  cases p.keys with
  | concat _ x y =>
    constructor
    · intro ok
      obtain ⟨_,made,done⟩ := unpack ok
      exact ⟨_,joined_iff.mp made,finish_iff.mp done⟩
    · rintro ⟨_,made,done⟩
      exact repack (joined_iff.mpr made) (finish_iff.mpr done)
  | yielded _ x y =>
    constructor
    · intro ok
      obtain ⟨_,made,done⟩ := unpack ok
      exact ⟨_,generated_iff.mp made,finish_iff.mp done⟩
    · rintro ⟨_,made,done⟩
      exact repack (generated_iff.mpr made) (finish_iff.mpr done)
  | loop _ _ => exact loops_iff


theorem check_iff : p.check strict = true ↔ ∃ last, Passed strict p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run strict with
    | none => rw [hit] at ok; cases ok
    | some last => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

theorem Passed.unique {u : World} (a : Passed strict p h) (b : Passed strict p u) :
    h = u := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex strict,read,ok⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  rw [Program.both,Bool.and_eq_true] at checked
  cases mode with
  | false => exact pass bind comment lex read checked.1
  | true => exact pass bind comment lex read checked.2
end JsProof.Test262.ClassAccessorKeys
