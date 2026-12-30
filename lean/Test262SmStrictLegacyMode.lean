import Test262SmStrictLegacyLex

/-!
All directives in the complete prologue contribute before the lexical early errors are checked. An EmptyStatement, numeric statement or function declaration closes the prologue. Nested functions inherit outer strictness while preserving the mode of their siblings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictLegacy
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)
open SmStrictSyntax (Request Probe)
open StringLegacy (decode digits Digits)

inductive Atom where
  | directive | escaped | nul | octal | number | empty
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Sequence where
  | done
  | atom (head : Atom) (rest : Sequence)
  | declare (name : String) (body rest : Sequence)
  deriving Repr, Lean.ToExpr

def Atom.legacy : Atom → Bool
  | .escaped | .octal => true
  | _ => false

-- The cook of non-directive literals is not observed by these probes.
-- Directive.localMode consults the raw bit and end of prologue only.
def Atom.item : Atom → Directive.Item
  | .directive => .literal (ascii "use strict") true
  | .escaped | .nul => .literal [] false
  | _ => .other

def Sequence.items : Sequence → Directive.Body
  | .done => []
  | .atom a rest => a.item :: rest.items
  | .declare _ _ rest => .other :: rest.items

def Sequence.mode (parent : Bool) (s : Sequence) := Directive.effective parent s.items

def Sequence.legal (here : Bool) : Sequence → Bool
  | .done => true
  | .atom a rest => (!(here && a.legacy)) && rest.legal here
  | .declare _ inner rest => inner.legal (inner.mode here) && rest.legal here

inductive Admissible : Bool → Sequence → Prop where
  | done : Admissible here .done
  | atom : (here = true → a.legacy = false) → Admissible here rest →
      Admissible here (.atom a rest)
  | declare : Admissible (inner.mode here) inner → Admissible here rest →
      Admissible here (.declare name inner rest)

theorem legal_iff {here : Bool} {s : Sequence} :
    s.legal here = true ↔ Admissible here s := by
  induction s generalizing here with
  | done => exact ⟨fun _ => .done,fun _ => rfl⟩
  | atom a rest ih =>
    rw [Sequence.legal,Bool.and_eq_true,ih,Bool.not_eq_true']
    constructor
    · rintro ⟨ok,tail⟩
      exact .atom (fun h => by rw [h] at ok;exact ok) tail
    · intro ok
      cases ok with
      | atom allowed tail =>
        refine ⟨?_,tail⟩
        cases here
        · rfl
        · exact allowed rfl
  | declare name inner rest first next =>
    rw [Sequence.legal,Bool.and_eq_true,first,next]
    constructor
    · rintro ⟨body,tail⟩;exact .declare body tail
    · intro hit;cases hit with | declare a b => exact ⟨a,b⟩

def Sequence.invalid (parent : Bool) (s : Sequence) := !(s.legal (s.mode parent))

theorem wrong_iff {s : Sequence} {parent : Bool} :
    s.invalid parent = true ↔ ¬ Admissible (s.mode parent) s := by
  rw [Sequence.invalid,← legal_iff]
  cases s.legal (s.mode parent) <;> decide

theorem retrospective (rest : Sequence) (parent : Bool) :
    (Sequence.atom .escaped (.atom .directive rest)).invalid parent = true := by
  cases parent <;> rfl

theorem stops (rest : Sequence) :
    (Sequence.atom .number rest).mode false = false := rfl

theorem sibling (rest : Sequence) (x : String) :
    (Sequence.declare x (.atom .directive .done) rest).mode false = false := rfl

def readAtom : Tokens → Option (Atom × Tokens)
  | ⟨.word "#strict",_⟩::ts => some (.directive,ts)
  | ⟨.word "#legacy",_⟩::ts => some (.escaped,ts)
  | ⟨.word "#nul",_⟩::ts => some (.nul,ts)
  | ⟨.word "#octal",_⟩::ts => some (.octal,ts)
  | ⟨.number _,_⟩::ts => some (.number,ts)
  | _ => none

def readSequence : Nat → Tokens → Option (Sequence × Tokens)
  | 0,_ => none
  | _+1,[] => some (.done,[])
  | _+1,⟨.rc,line⟩::ts => some (.done,⟨.rc,line⟩::ts)
  | n+1,⟨.semi,_⟩::ts => do
    let (rest,t) ← readSequence n ts
    pure (.atom .empty rest,t)
  | n+1,⟨.word "function",_⟩::⟨.word name,_⟩::ts => do
    guard (["f","g","invalid","notAnError1","notAnError2","notAnError3"].contains name)
    let (body,t) ← readSequence n (← take [.lp,.rp,.lc] ts)
    let (rest,t) ← readSequence n (← take [.rc] t)
    pure (.declare name body rest,t)
  | n+1,ts => do
    let (head,t) ← readAtom ts
    let (rest,t) ← readSequence n (← finish t)
    pure (.atom head rest,t)

def sequence (ts : Tokens) : Option Sequence := do
  let (s,[]) ← readSequence (ts.length+1) ts | none
  pure s

def inner (text : Text) : Option Sequence := do sequence (← tokens text)

def Decoded (text : Text) (s : Sequence) :=
  ∃ ts, tokens text = some ts ∧ Spelled text ts ∧ sequence ts = some s

theorem decoded_iff {text s} : inner text = some s ↔ Decoded text s := by
  constructor
  · intro ok
    obtain ⟨ts,scan,parsed⟩ := unpack ok
    exact ⟨ts,scan,spelled scan,parsed⟩
  · rintro ⟨ts,scan,_,parsed⟩
    exact GeneratorMeta.repack scan parsed

end JsProof.Test262.SmStrictLegacy
