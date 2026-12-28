import Test262EvalGlobalBody

/-!
CreateGlobalVarBinding, CreateGlobalFunctionBinding and EvaluateBody. Read the already-instantiated binding and save it to initial before any optional initializer. An empty final declaration carries the earlier assignment value through the statement list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalGlobal
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)
open AnnexEval (State Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)

def declare (s : State) (x : String) (deletable : Bool) : Option State := do
  let g ← LexicalDynamic.declare s.globals (key x) deletable
  pure {s with globals := g}

def create (a : Attributes) (s : State) : Option State := do
  let g ← Objects.Properties.define s.globals (key "f") a.fields
  pure {s with globals := g}

theorem created {a s t} (ok : create a s = some t) :
    Applied s.globals (key "f") a.fields t.globals ∧ t = {s with globals := t.globals} := by
  obtain ⟨_,made,ok⟩ := unpack ok
  cases ok
  exact ⟨Objects.Properties.define_iff.mp made,rfl⟩

def reserve (prior : Prior) (s : State) : Option State :=
  match prior with
  | .binding _ => declare s "x" false
  | _ => some s

def begin (p : Scenario) : Option State := do
  let s ← declare AnnexOverwrite.realm "initial" false
  let t ← reserve p.prior s
  let u ← if p.nul then write t "initial" (.primitive .null) else some t
  match p.prior with
  | .absent => pure u
  | .binding n => write u "x" (num n)
  | .property a => create a u

def definitions : Code → List Literal
  | .binding _ => []
  | .function n => [.number n]
  | .duplicate first last => [.text first,.text last]

def choose (bodies : List Literal) := bodies.reverse.head?

theorem last_binding (earlier : List Literal) (last : Literal) :
    choose (earlier ++ [last]) = some last := by
  rw [choose,List.reverse_append]
  rfl

theorem selected (c : Code) : choose (definitions c) = c.selected := by cases c <;> rfl

def instantiate (c : Code) (s : State) : Option State :=
  match choose (definitions c) with
  | none => declare s "x" true
  | some b =>
    let (i,t) := AnnexEval.allocate s b
    publish "f" t (.object i)

theorem created_function {c s t b} (found : c.selected = some b)
    (ok : instantiate c s = some t) :
    let (i,u) := AnnexEval.allocate s b
    Published "f" u (.object i) t ∧
      AnnexEval.own t.globals "f" = some (.object i) ∧
      AnnexEval.invoke t (.object i) = some b.value := by
  rw [instantiate,selected,found] at ok
  have step := publish_iff.mp ok
  refine ⟨step,repack step.visible rfl,?_⟩
  rw [step.frame]
  exact AnnexEval.newly_callable s b

theorem preserved_var {s : State} {d} (hit : s.globals.own (key "x") = some d) (initializer) :
    instantiate (.binding initializer) s = some s := by
  change declare s "x" true = _
  exact repack (LexicalDynamic.declare_existing hit true) rfl

theorem fresh_var {s : State} (empty : s.globals.own (key "x") = none)
    (ext : s.globals.extensible = true) (initializer) :
    ∃ t, instantiate (.binding initializer) s = some t ∧
      t.globals.own (key "x") = some (.fresh .undef) ∧
      ∀ k, k ≠ key "x" → t.globals.own k = s.globals.own k := by
  obtain ⟨g,h,fresh,others⟩ := LexicalDynamic.declare_new empty ext true
  exact ⟨{s with globals := g},repack h rfl,fresh,others⟩

def initializeVar : Code → State → Option State
  | .binding (some n),s => write s "x" (num n)
  | _,s => some s

def gate (direct strict : Bool) (c : Code) (s : State) :=
  EvalPreflight.preflight {} direct strict s.globals c.declarations

def evaluate (direct strict : Bool) (c : Code) (s : State) :
    Option (EvalResult.Completion × State) := do
  guard (gate direct strict c s = .ready .global)
  let t ← instantiate c s
  let v ← AnnexEval.own t.globals c.name
  let u ← write t "initial" v
  let w ← initializeVar c u
  guard (w.globals.own (key "initial") = some (.data v true true false))
  pure (.normal v,w)

def engine : Engine Code State := ⟨decode,evaluate⟩

structure Evaluated (direct strict : Bool) (c : Code) (s : State) (v : V)
    (t u w : State) : Prop where
  approved : gate direct strict c s = .ready .global
  installed : instantiate c s = some t
  loaded : AnnexEval.own t.globals c.name = some v
  stored : Written t "initial" v u
  initialized : initializeVar c u = some w
  finalSlot : w.globals.own (key "initial") = some (.data v true true false)

theorem evaluate_iff {direct strict c s completion w} :
    evaluate direct strict c s = some (completion,w) ↔
      ∃ v t u, completion = .normal v ∧ Evaluated direct strict c s v t u w := by
  constructor
  · intro ok
    obtain ⟨_,approved,ok⟩ := unpack ok
    obtain ⟨t,installed,ok⟩ := unpack ok
    obtain ⟨v,loaded,ok⟩ := unpack ok
    obtain ⟨u,stored,ok⟩ := unpack ok
    obtain ⟨_,initialized,ok⟩ := unpack ok
    obtain ⟨_,finalSlot,ok⟩ := unpack ok
    cases ok
    exact ⟨v,t,u,rfl,allowed approved,installed,loaded,write_iff.mp stored,initialized,
      allowed finalSlot⟩
  · rintro ⟨v,t,u,rfl,w⟩
    exact repack (permit w.approved) (repack w.installed (repack w.loaded
      (repack (write_iff.mpr w.stored) (repack w.initialized (repack (permit w.finalSlot) rfl)))))

theorem Evaluated.before_initializer {direct strict init s v t u w}
    (ok : Evaluated direct strict (.binding init) s v t u w)
    {d} (hit : s.globals.own (key "x") = some (.data d true true false)) :
    v = d ∧ t = s := by
  have eq := Option.some.inj (ok.installed.symm.trans (preserved_var hit init))
  refine ⟨?_,eq⟩
  have loaded := ok.loaded
  rw [eq] at loaded
  exact Option.some.inj (loaded.symm.trans (repack hit rfl))

theorem Evaluated.duplicate {direct strict first last s v t u w}
    (ok : Evaluated direct strict (.duplicate first last) s v t u w) :
    v = .object (AnnexEval.allocate s (.text last)).1 ∧
      AnnexEval.invoke w v = some (.primitive (.text last)) := by
  obtain ⟨_,slot,called⟩ := created_function (b := .text last) rfl ok.installed
  have eq := Option.some.inj (ok.loaded.symm.trans slot)
  have same : u = w := Option.some.inj ok.initialized
  rw [← same,ok.stored.frame,eq]
  exact ⟨rfl,called⟩

end JsProof.Test262.EvalGlobal
