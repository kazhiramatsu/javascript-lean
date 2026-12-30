import Test262SmIterationGcExpressions

/-!
Compile body forms from syntax. Ordinary factories, dynamic invocations, mapped and unmapped arguments, lexical capture, iterator receivers and with scope all feed the same suspension machine. No addition is assumed exact outside the supported small natural domain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmIterationGc
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V Store key num str flag ascii unpack repack)
open GeneratorControl (Flow Trace drive Exit injected)
open YieldDelegate (Request)

def pairStore (x y : V) : Store :=
  ⟨[{}, {prototype:=some 0, properties := [(key "x",.fresh x),(key "y",.fresh y)]}],()⟩

def field (h : Store) (name : String) : Option V := do
  let o ← h.node 1
  let .data v _ _ _ ← o.own (key name) | none
  pure v

theorem field_read {h x v} (seen : field h x = some v) (call : Calls Unit) :
    Get call h 1 (key x) (.object 1) 1 (.normal v,h) := by
  unfold field at seen
  obtain ⟨_,a,rest⟩ := unpack seen
  obtain ⟨d,b,c⟩ := unpack rest
  cases d <;> cases c
  exact ⟨_,.own a b,.data⟩

theorem member_receiver (x y : V) (call : Calls Unit) :
    Get call (pairStore x y) 1 (key "x") (.object 1) 1 (.normal x,pairStore x y) ∧
    Get call (pairStore x y) 1 (key "y") (.object 1) 1 (.normal y,pairStore x y) ∧
    Get call (pairStore x y) 1 (.symbol 0) (.object 1) 2 (.normal .undef,pairStore x y) :=
  ⟨field_read rfl _,field_read rfl _,get_iff.mpr rfl⟩

inductive Direct where
  | plain (xs : List V) (result : Option V)
  | save (first : V) (rest : List V)
  | loop (limit : Nat)
  | collection (x y : V)
  | scoped (outer inner : V)
  | single (e : Expression) (ret : Bool)
  | two (a b : Expression)
  | sum (a b : Expression)
  | rethrow (a b : Expression)
  | catchAdd (a b : Expression)
  deriving Repr, Lean.ToExpr

def Direct.build : Direct → Option Body
  | .plain vs out => some (sequence vs (.stop ((out.map Exit.returned).getD .normal)))
  | .save a rest => some (emit a (fun x => sequence rest (.stop (.returned x))))
  | .loop n => do
    guard (n ≤ 20)
    pure (sequence ((List.range n).map num) halt)
  | .collection a b => some (emit a fun _ => .perform .collect fun _ => sequence [b] halt)
  | .scoped x y => do
    let inner ← field (pairStore y .undef) "x"
    pure (sequence [x,inner,x] halt)
  | .single a true => some (operand a (fun x => .stop (.returned x)))
  | .single a false => some (pair a (fun _ => halt))
  | .two a b => some (pair a (fun _ => pair b (fun _ => halt)))
  | .sum a b => some (addBoth a b)
  | .rethrow a b => some (rewound a b)
  | .catchAdd a b => some (inCatch a b)

inductive Factory where
  | parameters (strict : Bool) (args updates : List V)
  | captured (args : List V)
  | arguments (args : List V)
  | receiver (x y : V)
  | method (x actual : V)
  deriving Repr, Lean.ToExpr

def Factory.values : Factory → Option (List V)
  | .parameters strict args updates => some (SmIterationGc.parameters strict args updates)
  | .captured args => some (SmIterationGc.parameters false args [])
  | .arguments args => some args
  | .receiver x y => do
    let h := pairStore x y
    pure [← field h "x",← field h "y"]
  | .method x _ => do pure [← field (pairStore x .undef) "x"]

inductive Source where
  | direct (d : Direct)
  | factory (f : Factory)
  | dynamic (construct : Bool) (args : List Text) (actual : Option (Nat × Nat))
  deriving Repr, Lean.ToExpr

def Source.generator : Source → Bool
  | .direct _ | .dynamic _ _ none => true
  | _ => false

def dynamic (construct : Bool) (args : List Text) (actual : Option (Nat × Nat)) :
    Option Body := do
  let p ← GeneratorMeta.Dynamic.compile (args.map Datum.text)
  match p.parameters,p.body,actual with
  | [],.empty,none => pure halt
  | [],.yieldNumber n,none => pure (sequence [num n] halt)
  | ["x","y"],.yieldSum "x" "y",some (a,b) =>
    guard (!construct && a < 10 && b < 10)
    pure (sequence [num (a+b)] halt)
  | _,_,_ => none

theorem split_dynamic (ok : dynamic newTarget args actual = some code) :
    ∃ fn, GeneratorMeta.Dynamic.compile (args.map Datum.text) = some fn ∧
      (∃ texts pt bt, GeneratorMeta.Dynamic.strings (args.map Datum.text) = some texts ∧
        GeneratorMeta.Dynamic.tokenize (GeneratorMeta.Dynamic.partition texts).1 = some pt ∧
        GeneratorMeta.Dynamic.tokenize (GeneratorMeta.Dynamic.partition texts).2 = some bt ∧
        GeneratorMeta.Dynamic.parameters 16 pt = some fn.parameters ∧
        GeneratorMeta.Dynamic.body bt = some fn.body) := by
  unfold dynamic at ok
  obtain ⟨fn,parsed,_⟩ := unpack ok
  exact ⟨fn,parsed,GeneratorMeta.Dynamic.separate parsed⟩

def Source.compile : Source → Option Body
  | .direct d => d.build
  | .factory f => do pure (sequence (← f.values) halt)
  | .dynamic construct args actual => SmIterationGc.dynamic construct args actual

-- Object.getPrototypeOf(function*() {}) carries GeneratorFunction as
-- constructor. Ordinary factories never pass instanceof GeneratorFunction.
def realm : GeneratorMeta.World :=
  let seed : GeneratorMeta.World := {helpers:=.plain}
  ((seed.ordinary "factory").2.generator "direct" ⟨[],.yieldNumber 1⟩).2

def identity (factory : Source) := if factory.generator then 14 else 12

theorem method_dispatch (source : Source) :
    realm.data 14 (key "constructor") = some (.object 4) ∧
    realm.instanceTest (.object (identity source)) 4 = some source.generator ∧
    GeneratorMeta.Chain realm.heap 5 (identity source) 12 source.generator := by
  unfold identity
  cases source.generator <;> exact ⟨rfl,rfl,GeneratorMeta.ancestor_iff.mp rfl⟩

structure Row where
  source : Source
  samples : Samples
  deriving Repr, Lean.ToExpr

def execute (r : Row) : Option Nat := do
  let b ← r.source.compile
  let n ← repeatRuns b r.samples.plan
  pure (copies r.source.generator n)

structure Evaluated (r : Row) (cost : Nat) : Prop where
  via : realm.instanceTest (.object (identity r.source)) 4 = some r.source.generator
  paths : ∃ b n, r.source.compile = some b ∧ Series b r.samples.plan n ∧
    copies r.source.generator n = cost

theorem evaluated_iff : execute r = some total ↔ Evaluated r total := by
  unfold execute
  constructor
  · intro ok
    obtain ⟨_,built,rest⟩ := unpack ok
    obtain ⟨_,runs,out⟩ := unpack rest
    exact ⟨(method_dispatch r.source).2.1,_,_,built,series_iff.mp runs,Option.some.inj out⟩
  · rintro ⟨_,_,_,built,runs,rfl⟩
    exact repack built (repack (series_iff.mpr runs) rfl)

end JsProof.Test262.SmIterationGc
