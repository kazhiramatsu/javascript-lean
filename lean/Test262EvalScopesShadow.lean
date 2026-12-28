import Test262EvalScopesQuery

/-!
At a catch a repeated var initializer writes the function-scoped binding across the catch record. A child function introduces a different binding and with has an ordinary own property. The harness must receive the exact Boolean true.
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

inductive SiteKind where
  | ordinary | function | catcher | withObject | nested
  deriving Lean.ToExpr

structure Source where
  alias : Bool
  text : Text
  deriving Lean.ToExpr

def Source.route (source : Source) : Route := if source.alias then .alias else .direct

structure LabelTest where
  key : String
  outside : Text
  initial : Text
  inside : Text
  site : SiteKind
  query : Source
  message : Option Text
  deriving Lean.ToExpr

def literal (value : Text) : V := .primitive (.text value)

def labelled (p : LabelTest) : State :=
  let visible := [variableSlot p.key (literal p.outside),variableSlot "testcase" testcase]
  let own := match p.site with
    | .withObject => [(key p.key,Descriptor.fresh (literal p.inside))]
    | _ => []
  initial visible own

def bound (s : State) (flag : Bool) (name : String) (v : V) : Option State := do
  let (actual,t) ← load s flag name
  guard (actual = v)
  pure t

theorem bound_iff {s b name v t} :
    bound s b name v = some t ↔ Loaded s b name v t := by
  constructor
  · intro ok
    obtain ⟨⟨w,u⟩,access,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    have hit : w = v := ScopeEval.allowed same
    cases ok
    cases hit
    exact load_iff.mp access
  · intro ok
    exact repack (load_iff.mpr ok) (repack (show guard (v = v) = some () by simp [guard]) rfl)

def alias (s : State) (caller : Bool) (i : Nat) (enabled : Bool) : Option State := do
  if enabled then
    let t ← bound s caller "eval" evaluator
    pure (t.bind i "_eval" evaluator)
  else pure s

def routine (p : LabelTest) (caller : Bool) : Option State := do
  let g ← bound (labelled p) caller "testcase" testcase
  let s ← alias (g.call 1 caller) caller 1 p.query.alias
  pure (s.bind 1 p.key (literal p.initial))

def enterCatch (s : State) (caller : Bool) (p : LabelTest) : Option State := do
  let c := (s.frame 2).bind 2 "e" (str "error")
  let (_,h) ← WithEval.assign (context p.key caller) c.chain (.frame 1)
    (fun heap => some (literal p.inside,heap)) c.heap
  pure {c with heap := h}

theorem caught {s caller p t} (ok : enterCatch s caller p = some t) :
    ∃ h, WithEval.Assigned (context p.key caller) (.frame 2 :: s.chain) (.frame 1)
      (fun heap => some (literal p.inside,heap))
      (setCell s.heap 2 "e" (str "error")) (literal p.inside) h ∧
      t.heap = h ∧ t.chain = .frame 2 :: s.chain := by
  obtain ⟨⟨v,h⟩,hit,ok⟩ := unpack ok
  obtain ⟨first,second,ref,rhs,wrote⟩ := WithEval.assign_iff.mp hit
  cases rhs
  cases ok
  exact ⟨h,⟨_,_,ref,rfl,wrote⟩,rfl,rfl⟩

def lexical (p : LabelTest) (caller : Bool) (s : State) : Option State :=
  match p.site with
  | .ordinary | .nested => some s
  | .function => some ((s.call 3 caller).bind 3 p.key (literal p.inside))
  | .catcher => enterCatch s caller p
  | .withObject => do
    guard (!caller)
    let t := s.bind 1 "o" withObject
    pure {t with chain := withScope :: t.chain}

def assertAvailable (s : State) (caller : Bool) := bound s caller "assert" assertion

def assertEval (s : State) (caller : Bool) (source : Source) : Option State := do
  let u ← assertAvailable s caller
  let (v,t) ← invoke u caller source.route source.text
  guard (v = flag true)
  pure t

theorem assertEval_iff {s caller source t} :
    assertEval s caller source = some t ↔
      ∃ u, Loaded s caller "assert" assertion u ∧
        Applied u caller source.route source.text (flag true) t := by
  constructor
  · intro ok
    obtain ⟨u,enter,ok⟩ := unpack ok
    obtain ⟨⟨v,z⟩,ran,ok⟩ := unpack ok
    obtain ⟨_,truth,ok⟩ := unpack ok
    have hit : v = flag true := ScopeEval.allowed truth
    cases ok
    cases hit
    exact ⟨u,bound_iff.mp enter,invoke_iff.mp ran⟩
  · rintro ⟨u,access,ran⟩
    exact repack (bound_iff.mpr access) (repack (invoke_iff.mpr ran)
      (repack (show _ = some () from rfl) rfl))

end JsProof.Test262.EvalScopes
