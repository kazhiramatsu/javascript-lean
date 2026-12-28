import Test262EvalScopesShadow

/-!
A nested direct eval creates private variable storage when the caller is strict. Otherwise it updates the caller's function frame. The inner alias preserves its intrinsic value and changes the lookup route. Returning to the caller retains the heap projection, displaced frames being unreachable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalScopes
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open FunctionAccess (Mode)
open Objects.Compound
open EvalResult (Site Engine)
open GeneratorMeta (hidden flag)

structure Nested where
  name : String
  value : Text
  query : Source
  deriving Lean.ToExpr

namespace Read

def optionalAlias : Reader Bool
  | ⟨.word "var",_⟩ :: ⟨.word "_eval",_⟩ :: ts => do
    pure (true,← take [.eq,.word "eval",.semi] ts)
  | ts => some (false,ts)

def source (aliasing : Bool) : Reader Source := fun ts => do
  let name := if aliasing then "_eval" else "eval"
  let (text,ts) ← textToken (← take [.word name,.lp] ts)
  pure (⟨aliasing,text⟩,← take [.rp] ts)

def labelledVar : Reader (String × Text) := fun ts => do
  let ⟨.word name,_⟩ :: tail ← take [.word "var"] ts | none
  guard (letters name)
  let (value,tail) ← textToken (← take [.eq] tail)
  pure ((name,value),← take [.semi] tail)

def nested : Reader Nested := fun ts => do
  let (aliasing,ts) ← optionalAlias ts
  let ((name,value),ts) ← labelledVar ts
  let (source,ts) ← source aliasing ts
  pure (⟨name,value,source⟩,← AsyncFromSync.finish ts)

end Read

def inner (text : Text) := AnnexConflict.textArgument Read.nested [text]

def varOwner (caller : Bool) : Nat := if caller then 5 else 1

def instantiate (s : State) (caller : Bool) (unit : Nested) : Option State := do
  let t := s.enter 5 true
  let u ← alias t caller (varOwner caller) unit.query.alias
  pure (u.bind (varOwner caller) unit.name (literal unit.value))

theorem instantiate_exact {s caller unit t} (ok : instantiate s caller unit = some t) :
    findCell (varOwner caller) unit.name t.heap.extra = some (literal unit.value) ∧
    (caller = true → varOwner caller ≠ 1) ∧ (caller = false → varOwner caller = 1) := by
  obtain ⟨u,_,ok⟩ := unpack ok
  cases ok
  exact ⟨read_after ..,by rintro rfl; decide,by rintro rfl; rfl⟩

def closeEval (s u : State) := {s with heap := u.heap}

def nested (s : State) (caller : Bool) (name : String) (text : Text) : Option State := do
  let callee ← bound s caller "eval" evaluator
  let unit ← inner text
  guard (unit.name = name)
  let entered ← instantiate callee caller unit
  let (v,t) ← invoke entered caller unit.query.route unit.query.text
  let outer := (closeEval callee t).bind 1 "r" v
  let u ← assertAvailable outer caller
  bound u caller "r" (flag true)

structure NestedRun (s : State) (caller : Bool) (name : String) (text : Text)
    (t : State) : Prop where
  computation : ∃ callee unit entered v after u,
    Loaded s caller "eval" evaluator callee ∧
    inner text = some unit ∧ AnnexConflict.Decoded Read.nested [text] unit ∧ unit.name = name ∧
    instantiate callee caller unit = some entered ∧
    Applied entered caller unit.query.route unit.query.text v after ∧
    Loaded ((closeEval callee after).bind 1 "r" v) caller "assert" assertion u ∧
    Loaded u caller "r" (flag true) t

theorem nested_iff {s caller name text t} :
    nested s caller name text = some t ↔ NestedRun s caller name text t := by
  constructor
  · intro ok
    obtain ⟨callee,dispatch,ok⟩ := unpack ok
    obtain ⟨unit,inside,ok⟩ := unpack ok
    obtain ⟨_,matchName,ok⟩ := unpack ok
    obtain ⟨entered,init,ok⟩ := unpack ok
    obtain ⟨⟨v,after⟩,ran,ok⟩ := unpack ok
    obtain ⟨u,check,ok⟩ := unpack ok
    exact ⟨callee,unit,entered,v,after,u,bound_iff.mp dispatch,inside,
      AnnexConflict.text_sound inside,ScopeEval.allowed matchName,init,invoke_iff.mp ran,
      bound_iff.mp check,bound_iff.mp ok⟩
  · rintro ⟨callee,unit,entered,v,after,u,dispatch,inside,_,matchName,init,ran,check,ok⟩
    exact repack (bound_iff.mpr dispatch) (repack inside
      (repack (show _ = some () by simp [guard,matchName]) (repack init
        (repack (invoke_iff.mpr ran) (repack (bound_iff.mpr check) (bound_iff.mpr ok))))))

def exercise (caller : Bool) (p : LabelTest) (u : State) :=
  match p.site with
  | .nested => nested u caller p.key p.query.text
  | _ => assertEval u caller p.query

def lookupRun (caller : Bool) (p : LabelTest) : Option State := do
  let s ← routine p caller
  let u ← lexical p caller s
  let t ← exercise caller p u
  let closed := closeEval (labelled p) t
  guard (closed.slot p.key = some (.data (literal p.outside) true true false))
  guard (closed.slot "testcase" = some (.data testcase true true false))
  pure closed

structure LookupChecked (caller : Bool) (p : LabelTest) (t : State) : Prop where
  started : ∃ s u after, routine p caller = some s ∧ lexical p caller s = some u ∧
    exercise caller p u = some after ∧ t = closeEval (labelled p) after
  variableSlot : t.slot p.key = some (.data (literal p.outside) true true false)
  routineSlot : t.slot "testcase" = some (.data testcase true true false)

theorem lookup_iff {caller p t} :
    lookupRun caller p = some t ↔ LookupChecked caller p t := by
  constructor
  · intro ok
    obtain ⟨s,enter,ok⟩ := unpack ok
    obtain ⟨u,context,ok⟩ := unpack ok
    obtain ⟨a,eval,ok⟩ := unpack ok
    obtain ⟨_,x,ok⟩ := unpack ok
    obtain ⟨_,f,ok⟩ := unpack ok
    cases ok
    exact ⟨⟨s,u,a,enter,context,eval,rfl⟩,ScopeEval.allowed x,ScopeEval.allowed f⟩
  · rintro ⟨⟨s,u,a,enter,context,eval,rfl⟩,x,f⟩
    exact repack enter (repack context (repack eval
      (repack (show _ = some () by simp [guard,x]) (repack (show _ = some () by simp [guard,f]) rfl))))

end JsProof.Test262.EvalScopes
