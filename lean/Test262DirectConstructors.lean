import Test262Constructors

/-! Direct assert.throws callbacks without isConstructor.js. Ordinary
built-in methods reuse Constructors.EvaluateNew. ECMA-262 (2025)
§§20.1.3, 20.2.3 and 20.5.3 give the three additional prototype
identities. Function.prototype is callable but lacks [[Construct]].
The optional throw following new is unreachable only if new rejects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 8000

namespace JsProof.Test262.DirectConstructors
open Values
abbrev Library := Constructors.Library

structure Statement where
  form : Constructors.Callback
  target : Constructors.Path
  args : List Constructors.Argument
  sentinel : Bool
  message : Option Text
  deriving Repr, Lean.ToExpr

def Statement.attempt (s : Statement) : Constructors.Attempt :=
  ⟨none,s.form,s.target,s.args,s.message⟩

private abbrev Input := List Source.Kind

private def arg : Input → Option (Constructors.Argument × Input)
  | .lc :: .rc :: rest => some (.object,rest)
  | .lb :: .rb :: rest => some (.array,rest)
  | .text s :: rest => some (.literal (.text s),rest)
  | .decimal n :: rest =>
    if n ≤ 2^53 then some (.literal (.number false n),rest) else none
  | .word "null" :: rest => some (.literal .null,rest)
  | .word "undefined" :: rest => some (.literal .undef,rest)
  | .word "true" :: rest => some (.literal (.flag true),rest)
  | .word "false" :: rest => some (.literal (.flag false),rest)
  | _ => none

private def arguments : Nat → Input → Option (List Constructors.Argument × Input)
  | _, .rp :: .semi :: rest => some ([],rest)
  | n+1, xs => do
    let (a,more) ← arg xs
    match more with
    | .rp :: .semi :: rest => return ([a],rest)
    | .comma :: tail => do
      let (args,tail) ← arguments n tail
      return (a :: args,tail)
    | _ => none
  | _, _ => none

private def member : Input → Option (Constructors.Path × Input)
  | .word root :: .dot :: .word "prototype" :: .dot :: .word key :: rest =>
    some (⟨root,["prototype",key]⟩,rest)
  | .word root :: .dot :: .word key :: rest => some (⟨root,[key]⟩,rest)
  | _ => none

private def callback : Input → Option (Constructors.Callback × Input)
  | .word "function" :: .lp :: .rp :: .lc :: .word "new" :: rest => some (.function,rest)
  | .lp :: .rp :: .question :: .lc :: .word "new" :: rest => some (.arrow,rest)
  | _ => none

private def assertion : Input → Option (Statement × Input)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma :: body => do
    let (form,rest) ← callback body
    let (target,tail) ← member rest
    let (args,afterNew) ← match tail with
      | .semi :: xs => some ([],xs)
      | .lp :: xs => arguments xs.length xs
      | _ => none
    let (marker,finish) ← match afterNew with
      | .rc :: xs => some (false,xs)
      | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp ::
          .semi :: .rc :: xs => some (true,xs)
      | _ => none
    match finish with
    | .rp :: .semi :: xs => return (⟨form,target,args,marker,none⟩,xs)
    | .comma :: .text msg :: .rp :: .semi :: xs => return (⟨form,target,args,marker,some msg⟩,xs)
    | _ => none
  | _ => none

private def statements : Nat → Input → Option (List Statement)
  | _, [] => some []
  | n+1, xs => do
    let (s,more) ← assertion xs
    return s :: (← statements n more)
  | _, _ => none

private def sameLine : Arrow.Tokens → Bool
  | [] => true
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _ :: ts => sameLine ts

def parse (ts : Arrow.Tokens) : Option (List Statement) := do
  guard (sameLine ts)
  statements ts.length (ts.map Source.Token.kind)

inductive Prototype where
  | object | function | error
  deriving Repr, DecidableEq

def prototype : List String → Option Prototype
  | ["Object","prototype"] => some .object
  | ["Function","prototype"] => some .function
  | ["Error","prototype"] => some .error
  | _ => none

structure Capabilities where
  call : Bool
  construct : Bool

def Prototype.slots : Prototype → Capabilities
  | .function => ⟨true,false⟩
  | .object | .error => ⟨false,false⟩

theorem Prototype.no_construct (p : Prototype) : p.slots.construct = false := by
  cases p <;> rfl

inductive Verdict where
  | normal | typeError | sentinelError
  deriving DecidableEq

def finish (sentinel : Bool) : Verdict → Verdict
  | .normal => if sentinel then .sentinelError else .normal
  | abrupt => abrupt

theorem finish_iff (sentinel : Bool) (v : Verdict) :
    finish sentinel v = .typeError ↔ v = .typeError := by
  cases v <;> cases sentinel <;> decide

inductive Evaluated (library : Library) (now : Number) (s : Statement) (start : Nat) :
    Verdict → Nat → Prop where
  | method : Constructors.EvaluateNew (library s.target.root) now s.attempt start .typeError stop →
    Evaluated library now s start .typeError stop
  | builtin : Constructors.Resolves now none s.target names →
    prototype names = some p → Constructors.Arguments start s.args actual stop →
    p.slots.construct = false → Evaluated library now s start .typeError stop

def Statement.check (library : Library) (s : Statement) : Bool :=
  (prototype s.target.names).isSome || s.attempt.check (library s.target.root)

section
variable {library : Library} {s : Statement} {now : Number} {start stop : Nat} {v : Verdict}

theorem Statement.run (ok : s.check library = true) (now : Number) (start : Nat) :
    Evaluated library now s start .typeError (Constructors.evaluate start s.args).2 := by
  cases found : prototype s.target.names with
  | none =>
    simp only [Statement.check,found,Option.isSome_none,Bool.false_or] at ok
    exact .method (Constructors.Attempt.run ok now start)
  | some p =>
    exact .builtin .direct found (Constructors.evaluate_steps _ _) p.no_construct

theorem Evaluated.checked (ev : Evaluated library now s start v stop) : s.check library = true := by
  rw [Statement.check,Bool.or_eq_true]
  cases ev with
  | method run => exact .inr run.checked
  | builtin resolved hit args nc =>
    cases resolved
    rw [hit]
    exact .inl rfl

theorem Evaluated.result (ev : Evaluated library now s start v stop) :
    finish s.sentinel v = .typeError ∧ stop = (Constructors.evaluate start s.args).2 := by
  cases ev with
  | method run => exact ⟨rfl,run.result.2⟩
  | builtin _ _ args _ =>
    rw [Constructors.arguments_iff.mp args]
    exact ⟨rfl,rfl⟩

end

inductive Runs (library : Library) (now : Number) : List Statement → Nat → Nat → Prop where
  | done : Runs library now [] start start
  | next : Evaluated library now s start v mid → finish s.sentinel v = .typeError →
    Runs library now rest mid stop → Runs library now (s :: rest) start stop

def check (library : Library) (ss : List Statement) : Bool := ss.all (Statement.check library)

theorem runs_iff (library : Library) (ss : List Statement) :
    check library ss = true ↔ ∀ now start, ∃ stop, Runs library now ss start stop := by
  constructor
  · intro ok now start
    unfold check at ok
    induction ss generalizing start with
    | nil => exact ⟨_,.done⟩
    | cons s ss ih =>
      rw [List.all_cons,Bool.and_eq_true] at ok
      have first := s.run ok.1 now start
      obtain ⟨_,more⟩ := ih ok.2 (Constructors.evaluate start s.args).2
      exact ⟨_,.next first rfl more⟩
  · intro all
    obtain ⟨stop,run⟩ := all .posZero 0
    clear all
    unfold check
    generalize (0 : Nat) = start at run
    induction run with
    | done => rfl
    | next first _ _ ih =>
      rw [List.all_cons,Bool.and_eq_true]
      exact ⟨first.checked,ih⟩

def Pass (library : Library) (strict : Bool) (effective : String) : Prop :=
  ∃ ts ss, Arrow.Lexed strict effective ts ∧ parse ts = some ss ∧ ss ≠ [] ∧
    ∀ now start, ∃ stop, Runs library now ss start stop

theorem pass (library : Library) {src header body : String} {ts : Arrow.Tokens} {ss : List Statement}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : Arrow.lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check library ss = true) (strict : Bool) :
    Pass library strict (script strict src) :=
  ⟨ts,ss,Arrow.lexed bind comment tokens strict,parsed,nonempty,(runs_iff library ss).mp ok⟩

end JsProof.Test262.DirectConstructors
