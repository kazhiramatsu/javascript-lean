import Test262DataViewConstructObserve
import Test262DataViewConstructSyntax

/-! The two resource outcomes quantify independently of strict mode.
The source theorem also binds whether the specific detachment host
helper is used. No other helper calls are in this language. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewConstruct
open Objects DataViews Construction

def check (p : Program) := p.valid && DataViewResize.both fun resources =>
  let out := execute p resources
  assertion p resources out && flag p out.2

structure Passed (p : Program) (resources : Bool) (out : Output State) : Prop where
  constructed : Constructs (input p resources) (create p resources) p.heap out
  assertionOK : assertion p resources out = true
  effect : flag p out.2 = true

structure Verified (p : Program) : Prop where
  allowed : p.valid = true
  source : Constructors.Binds (Properties.standard "Reflect")
    ["Reflect","construct"] ⟨["Reflect"],"construct","construct",2⟩
  constructible : Constructible p.target
  all : ∀ resources, ∃ out, Passed p resources out

variable {p : Program} {r : Bool} {out other : Output State}

theorem reflect_intrinsic : Constructors.Binds (Properties.standard "Reflect")
    ["Reflect","construct"] ⟨["Reflect"],"construct","construct",2⟩ :=
  Constructors.lookup_iff.mp rfl

theorem verified_iff : check p = true ↔ Verified p := by
  rw [check,Bool.and_eq_true,DataViewResize.both_iff]
  constructor
  · rintro ⟨valid,all⟩
    refine ⟨valid,reflect_intrinsic,new_target p.target,fun resources => ?_⟩
    have ok := all resources
    dsimp only at ok
    rw [Bool.and_eq_true] at ok
    exact ⟨_,constructs_iff.mp rfl,ok.1,ok.2⟩
  · intro good
    refine ⟨good.allowed,fun resources => ?_⟩
    obtain ⟨result,pass⟩ := good.all resources
    dsimp only
    rw [execute,constructs_iff.mpr pass.constructed,pass.assertionOK,pass.effect];rfl

theorem Passed.unique (x : Passed p r out) (y : Passed p r other) : out = other :=
  x.constructed.unique y.constructed

theorem Verified.each (ok : Verified p) (resources : Bool) :
    ∃ t, Passed p resources t ∧ ∀ u, Passed p resources u → u = t := by
  obtain ⟨t,pass⟩ := ok.all resources
  exact ⟨t,pass,fun _ other => other.unique pass⟩

theorem Passed.thrown (ok : Passed p r out) (test : p.expected = .thrown name) :
    ∃ fault, out.1 = .error fault ∧ errorName fault = some name := by
  have checked := ok.assertionOK
  rw [assertion,test] at checked
  dsimp only at checked
  cases result : out.1 with
  | ok _ => rw [result] at checked;cases checked
  | error f => rw [result] at checked;exact ⟨f,rfl,of_decide_eq_true checked⟩

theorem Passed.captured (ok : Passed p r out) (test : p.expected = .captured) :
    ∃ tag, capture out.1 = some tag ∧ out.2.extra.expected = some tag := by
  apply caught_iff.mp
  have checked := ok.assertionOK
  rw [assertion,test] at checked
  exact checked

theorem Passed.prototype (ok : Passed p r out) (test : p.expected = .prototype ctor proto) :
    ∃ v, out.1 = .ok v ∧ constructorRead p r out.2 v ctor = true ∧
      prototypeRead out.2 v proto = true := by
  have checked := ok.assertionOK
  rw [assertion,test] at checked
  dsimp only at checked
  cases result : out.1 with
  | error _ => rw [result] at checked;cases checked
  | ok v => rw [result] at checked;exact ⟨v,rfl,(Bool.and_eq_true _ _ |>.mp checked)⟩

theorem Passed.length (ok : Passed p r out) (test : p.expected = .length ctor n) :
    ∃ v, out.1 = .ok v ∧ constructorRead p r out.2 v ctor = true ∧
      byteLength out.2 v n = true := by
  have checked := ok.assertionOK
  rw [assertion,test] at checked
  dsimp only at checked
  cases result : out.1 with
  | error _ => rw [result] at checked;cases checked
  | ok v => rw [result] at checked;exact ⟨v,rfl,(Bool.and_eq_true _ _ |>.mp checked)⟩

def Pass (host strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ p.host = host ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {host : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (uses : program.host = host) (ok : check program = true)
    (strict : Bool) : Pass host strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,uses,verified_iff.mp ok⟩

end JsProof.Test262.DataViewConstruct
