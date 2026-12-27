import Test262DynamicArgumentAbruptRun

/-!
Two synchronous assert.throws calls with complete Script consumption. Track the line terminator restriction after throw and semicolon insertion at the accessor and statement boundaries. All accepted identifiers are fresh in the pinned harness realm. The second argument reference must be unbound even after the declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicArgumentAbrupt
open Values
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync.Read (take name sameLine)

def assertion (expected : String) (ts : Tokens) : Option Tokens :=
  take [.word "assert",.dot,.word "throws",.lp,.word expected,.comma,
    .word "function",.lp,.rp,.lc,.word "import",.lp] ts

def finish (ts : Tokens) : Option Tokens := do
  let ⟨.str _,_⟩ :: t ← take [.rp,.semi,.rc,.comma] ts | none
  take [.rp,.semi] t

def beforeBrace : Tokens → Option Tokens
  | ⟨.semi,_⟩ :: t => take [.rc] t
  | ts => take [.rc] ts

def statementEnd : Tokens → Option Tokens
  | ⟨.semi,_⟩ :: t => some t
  | ⟨x,true⟩ :: t => some (⟨x,true⟩ :: t)
  | _ => none

def parse (ts : Tokens) : Option Subject := do
  let (obj,t) ← name (← take [.word "const"] ts)
  let (k,t) ← name (← take [.eq,.lc,.word "get"] t)
  let t ← take [.lp,.rp,.lc,.word "throw"] t
  guard (sameLine t)
  let ⟨.str message,_⟩ :: t ← take [.word "new",.word "Test262Error",.lp] t | none
  let t ← beforeBrace (← take [.rp] t)
  let t ← statementEnd (← take [.rc] t)
  let t ← assertion "Test262Error" t
  let t ← finish (← take [.word obj,.dot,.word k] t)
  let (missing,t) ← name (← assertion "ReferenceError" t)
  let [] ← finish t | none
  return ⟨obj,k,message,missing⟩

def readSource (strict : Bool) (source : String) : Option Subject := do
  parse (← Runtime.tokenize strict source)

theorem decoded {strict source p} (h : readSource strict source = some p) :
    ∃ ts, Runtime.Lex.Scanned true true (bytes source) ts ∧ parse ts = some p := by
  obtain ⟨ts,read,ok⟩ := Objects.Assign.bind_some_iff.mp h
  exact ⟨ts,Runtime.tokenize_sound read,ok⟩

def Subject.allowed (p : Subject) : Bool :=
  Realm.available p.missing && decide (Runtime.restricted p.binding = false) &&
    decide (p.missing ≠ p.binding)

def check (source : String) := (readSource false source).any Subject.allowed

structure Completed (strict : Bool) (source : String) (p : Subject) : Prop where
  parsed : readSource strict source = some p
  absent : Realm.available p.missing = true
  ready : prepare p = some (initialized p)
  unbound : Runtime.resolve (initialized p) p.missing = .unresolvable
  getter : first p (initialized p) {} = some (.abrupt (.error (.object 6)),{},afterGetter p)
  reference : second p (initialized p) {} (afterGetter p) =
    some (.abrupt (.error (.object 7)),{},afterBoth p)
  completed : ∀ s, run p s = some (.undef,s,afterBoth p)

def Pass (strict : Bool) (source : String) := ∃ p, Completed strict source p

theorem sound {source} (ok : check source = true) : ∀ strict, Pass strict source := by
  unfold check at ok
  cases h : readSource false source with
  | none => rw [h] at ok; cases ok
  | some p =>
    rw [h] at ok
    change p.allowed = true at ok
    rw [Subject.allowed,Bool.and_eq_true,Bool.and_eq_true] at ok
    have fresh := of_decide_eq_true ok.2
    have allowed := of_decide_eq_true ok.1.2
    obtain ⟨getter,ref⟩ := evaluated {} fresh
    intro strict
    refine ⟨p,?_,ok.1.1,prepared allowed,(references fresh).2.1,getter,ref,
      fun s => preserved s allowed fresh⟩
    cases strict with
    | false => exact h
    | true => unfold readSource; rw [Runtime.tokenize_strict]; exact h

theorem Completed.no_host {strict source p} (h : Completed strict source p) :
    ∃ s heap, run p {} = some (.undef,s,heap) ∧ s.fresh = 0 ∧ s.calls = [] ∧
      heap.extra = 1 ∧ heap.nodes.length = 8 :=
  ⟨_,_,h.completed {},rfl,rfl,rfl,rfl⟩

theorem Completed.fresh_realm {strict source p} (h : Completed strict source p) :
    Realm.names.contains p.missing = false :=
  Realm.unreserved h.absent

end JsProof.Test262.DynamicArgumentAbrupt
