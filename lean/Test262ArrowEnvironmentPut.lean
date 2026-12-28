import Test262ArrowEnvironmentEval

/-!
ECMA-262 (2025) §§6.2.5.6, 13.5.3 and 10.2.11. Unresolvable writes,
block-body completion, and the lexical default parameter named x.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowEnvironment
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open GeneratorMeta (fn hidden)
open EvalScopes (State Record Chain Memory Store variableSlot initial globalThis withScope
  withObject evaluator global context lookupValue lookupValue_iff Resolved)
open Objects.Compound
open EvalResult (Engine Site perform)

/-- The reference error's class is represented by a dedicated prototype
in slot 5. The constructor and unrelated Object.prototype properties
are unreachable in this fragment. A thrown value must have been freshly
allocated via this path. -/
def errorObject : Object := {prototype := some 5}

def reference (h : Store) : V × Store :=
  let (id,t) := h.allocate errorObject
  (.object id,t)

def unresolved (strict : Bool) : Env.Context Memory :=
  { context "foo" strict with referenceError := reference }

def write (s : State) (strict : Bool) (n : Nat) :=
  Objects.Assignment.Env.actions (unresolved strict) 0 s.chain (fun h _ => some (.normal (num n),h))

def update (w : World) (strict : Bool) (n : Nat) : Option (Outcome Memory V) :=
  Objects.Assignment.run (write w.scope strict n) w.scope.heap

theorem strict_missing {w : World} {h}
    (missing : Env.Resolves (unresolved true) w.scope.heap w.scope.chain (.normal none,h))
    (n : Nat) :
    update w true n = some (.throwValue (reference h).1,(reference h).2) ∧
    h.node (h.allocate errorObject).1 = none ∧
    (reference h).2.node (h.allocate errorObject).1 = some errorObject :=
  ⟨Objects.Assignment.Env.strict_missing missing rfl rfl rfl,
    h.allocate_fresh _,h.node_allocate _⟩

theorem sloppy_missing {w : World} {h t} {b : Bool} {n : Nat}
    (missing : Env.Resolves (unresolved false) w.scope.heap w.scope.chain (.normal none,h))
    (set : Objects.Set (unresolved false).calls h 0 (.string (ascii "foo")) (num n) globalThis
      h.nodes.length (.normal b,t)) : update w false n = some (.normal (num n),t) :=
  Objects.Assignment.Env.implicit_global missing rfl rfl set

/-- The body of the underscore arrow invokes PutValue. Normal completion
of the expression statement in a block body becomes undefined. -/
def put (w : World) (strict : Bool) (n : Nat) : Option (Objects.Completion V × World) := do
  let t := {w with scope := w.scope.bind 10 "_" .undef}
  let (c,h) ← update t strict n
  pure (c.map (fun _ => .undef),t.move h)

theorem put_iff {w strict n result u} :
    put w strict n = some (result,u) ↔
      let s := w.scope.bind 10 "_" .undef
      ∃ c h, Objects.Assignment.Executes (write s strict n) s.heap (c,h) ∧
        result = c.map (fun _ => .undef) ∧ u = ({w with scope := s} : World).move h := by
  constructor
  · intro ok
    obtain ⟨⟨c,h⟩,step,ok⟩ := unpack ok
    cases ok
    exact ⟨c,h,Objects.Assignment.run_iff.mp step,rfl,rfl⟩
  · rintro ⟨c,h,step,rfl,rfl⟩
    exact repack (Objects.Assignment.run_iff.mpr step) rfl

/-- The default is evaluated in the parameter environment in the absence
of an argument. Its body gets a separate variable environment. -/
def defaultBody (w : World) (strict : Bool) : Option (Objects.Completion V × World) := do
  guard (strict = false)
  let (x,t) ← w.read strict "yield" global
  let r := {t with scope := (t.scope.bind 10 "x" x).frame 12}
  let (_,u) ← assignGlobal r strict "paramValue"
    (WithEval.fetch (context "x" strict) r.scope.chain (.frame 10))
  pure (.normal .undef,u)

theorem defaultBody_iff {w strict c u} :
    defaultBody w strict = some (c,u) ↔
      strict = false ∧ c = .normal .undef ∧
        ∃ x t, Reads w strict "yield" global x t ∧
          let r := {t with scope := (t.scope.bind 10 "x" x).frame 12}
          ∃ v, assignGlobal r strict "paramValue"
            (WithEval.fetch (context "x" strict) r.scope.chain (.frame 10)) = some (v,u) := by
  constructor
  · intro ok
    obtain ⟨_,sloppy,ok⟩ := unpack ok
    obtain ⟨⟨x,t⟩,value,ok⟩ := unpack ok
    obtain ⟨⟨v,r⟩,step,ok⟩ := unpack ok
    cases ok
    exact ⟨allowed sloppy,rfl,x,t,reads_iff.mp value,v,step⟩
  · rintro ⟨sloppy,rfl,x,t,value,v,step⟩
    exact repack (permit sloppy) (repack (reads_iff.mpr value) (repack step rfl))

end JsProof.Test262.ArrowEnvironment
