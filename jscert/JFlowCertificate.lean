import JFlowReadFormula

/-!
A source-bound certificate for modules of single-return numeric functions.
The obligations refer only to parameter lookup, a Test262 execution and
the supplied contract. The conclusion includes termination and safety
under the source call semantics for every declaration in the module.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Certificate
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

variable {m : Module} {s : World} {h : BinaryScript.World}
  {term : ReadFormula.Term} {x : String} {v : Val} {keys : List String}

def names : ReadFormula.Term → List String
  | .constant .. => []
  | .arg key => [key]
  | .parens a | .prefixOp _ a => names a
  | .arithmetic _ a b | .choice _ a b => names a ++ names b
  | .before j _ => Empty.elim j

/-- A missing binding cannot satisfy Ready. Even if a name occurs more
than once, every copy gets the same value from the entry frame. -/
def locals (m : Module) (s : World) : List String → BinaryScript.World
  | [] => BinaryScript.initial
  | key :: rest =>
    BinaryScript.put (locals m s rest) key ((Module.lookup m s key).getD .undef)

theorem stored (present : x ∈ keys) (read : Module.lookup m s x = some v) :
    BinaryScript.lookup (locals m s keys) x = some v := by
  induction keys with
  | nil => cases present
  | cons key rest ih =>
    change (((key,(Module.lookup m s key).getD .undef) :: (locals m s rest).extra.locals).find?
      (fun p => p.1 == x)).map Prod.snd = _
    rw [List.find?_cons]
    by_cases same : key = x
    · cases same
      have cmp : (x == x) = true := @decide_eq_true _ (String.decEq x x) rfl
      rw [cmp,read]
      rfl
    · dsimp only
      have cmp : (key == x) = false := @decide_eq_false _ (String.decEq key x) same
      rw [cmp]
      exact ih ((List.mem_cons.mp present).resolve_left (Ne.symm same))

def Ready (m : Module) (s : World) (term : ReadFormula.Term) : Prop :=
  ∀ key ∈ names term, ∃ v, Scalar v ∧ Module.lookup m s key = some v

theorem requires (bound : ∀ key ∈ names term, Bound m s h key) :
    Inputs m s h id term := by
  induction term with
  | constant => trivial
  | arg i => exact bound i (.head _)
  | parens _ ih | prefixOp _ _ ih => exact ih bound
  | arithmetic _ _ _ l r | choice _ _ _ l r =>
    exact ⟨l (fun _ key => bound _ (List.mem_append_left _ key)),
      r (fun _ key => bound _ (List.mem_append_right _ key))⟩
  | before empty => cases empty

theorem installed (ok : Ready m s term) :
    Inputs m s (locals m s (names term)) id term := by
  apply requires
  intro key present
  obtain ⟨w,sc,read⟩ := ok _ present
  exact ⟨w,sc,read,stored present read⟩

def observed (m : Module) (s : World) (t : ReadFormula.Term) : Option Reply :=
  let context := locals m s (names t)
  (BinaryScript.evaluate true (replay id t) context).map (fun pair => reply pair.1)

variable {sys : Machine} {n : Nat} {fn : Flow.Decl} {c : Flow.Contract} {cs : Contracts}

theorem exact (compiled : function n fn = some term) (ok : Ready m s term) (out : Reply)
    (last : World) : Runs sys (body m fn.body) s out last ↔
      last = s ∧ observed m s term = some out := by
  have check := stable (sys := sys) compiled (installed ok)
  rw [check.exact]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r,hit,rfl⟩
    dsimp only [observed]
    rw [hit]
    rfl
  · intro hit
    obtain ⟨⟨r,u⟩,step,rfl⟩ := Objects.Assign.map_some hit
    obtain ⟨rfl,_⟩ := check.replay step
    exact ⟨_,step,rfl⟩

def entry (fn : Flow.Decl) (heap : Heap) (receiver : Val) (args : List Val) : World :=
  ⟨heap,[Env.params fn.params args],receiver⟩

def Obligation (m : Module) (fn : Flow.Decl) (t : ReadFormula.Term) (c : Flow.Contract) : Prop :=
  ∀ heap receiver args, c.pre heap receiver args →
    let s := entry fn heap receiver args
    Ready m s t ∧ ∃ out, observed m s t = some out ∧ c.post heap receiver args out heap

structure Proof (n : Nat) (m : Module) (fn : Flow.Decl) (c : Flow.Contract) : Prop where
  named : c.name = fn.name
  live : c.live m
  compiled : ∃ term, function n fn = some term ∧ Obligation m fn term c

theorem satisfies (proof : Proof n m fn c) (cs : Contracts) : Satisfies m cs fn c := by
  obtain ⟨t,compiled,inputs⟩ := proof.compiled
  refine ⟨proof.named,proof.live,?_⟩
  intro heap receiver args allowed
  obtain ⟨ready,out,got,post⟩ := inputs heap receiver args allowed
  exact ⟨out,entry fn heap receiver args,(exact compiled ready _ _).mpr ⟨rfl,got⟩,post⟩

inductive Aligned (n : Nat) (m : Module) : Module → Contracts → Prop where
  | nil : Aligned n m [] []
  | cons {d : Flow.Decl} {c : Flow.Contract} {ds : Module} {rest : Contracts} :
      Proof n m d c → Aligned n m ds rest → Aligned n m (d::ds) (c::rest)

theorem covers {decls : Module} {specs : Contracts}
    (all : Aligned n m decls specs) (cs : Contracts) :
    Checks m cs decls specs := by
  induction all with
  | nil => exact .nil
  | cons first _ rest => exact .cons (satisfies first cs) rest

structure File (src : String) (n : Nat) (m : Module) (cs : Contracts) : Prop where
  parsed : Flow.parse src = .ok m
  nonempty : m ≠ []
  distinct : (m.map Flow.Decl.name).Nodup
  complete : Aligned n m m cs

variable {src : String}

theorem File.verified (file : File src n m cs) : Flow.Verified m cs :=
  ⟨file.nonempty,file.distinct,covers file.complete cs⟩

theorem File.checked (file : File src n m cs) : ModuleResult src m cs :=
  file.verified.result file.parsed

theorem forBigInt {answer : Int → Reply} {domain : Int → Prop} {witness : Int}
    (live : domain witness) (compiled : function n fn = some term)
    (run : ∀ heap r x, domain x →
      let s := entry fn heap r [big x]
      Ready m s term ∧ observed m s term = some (answer x)) :
    Proof n m fn (single fn.name big domain answer) := by
  refine ⟨rfl,single_live (x := witness) trivial live,term,compiled,?_⟩
  rintro heap r args ⟨x,rfl,ok⟩
  obtain ⟨ready,checked⟩ := run heap r x ok
  refine ⟨ready,_,checked,rfl,?_⟩
  intro y eq _
  cases eq
  rfl

end JsProof.JSCert.FlowBridge.Certificate
