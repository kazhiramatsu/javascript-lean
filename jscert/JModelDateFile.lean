import JModelDateProgram
import JModelPipeline
import FlowLinear

/-!
The same starting store, receiver list and final store work for every
method body and machine expansion. A concrete live realm witnesses the
hypotheses even when no client realm is supplied.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DateGate
open Test262 Test262.DateBrand
open Objects Objects.Dates
open DateRealm (Realm Live)
open GeneratorMeta (V key str)
open Flow (Plan Runs System)

variable {Q R : Type} {sys : System Store Q R}
  {w t : Store} {r : Realm} {m : Method} {v : V}
  {strict : Bool} {seed : SymbolId} {args : List V}

open TemporalLex (Tokens lexAll)
variable {p : DateBrand.Program} {src input : String}

def Path (p : DateBrand.Program) (r : Realm) (seed : SymbolId) (w t : Store) :=
  ∀ (Q R A : Type) (exp : Flow.Expansion Store Q R) (k : Body Q R A),
    Flow.VM.Trace exp (Flow.VM.start (program p r seed k) w) (Flow.VM.start (.done ()) t)

def Checked (p : DateBrand.Program) :=
  p.method.listed = true ∧ p.calls.isEmpty = false ∧
    ∀ r seed w, Live r p.method w → w.heap.extra = 0 →
      Expected p r ∧ ∃ t, Path p r seed w t ∧ Result p w t

theorem paths (ok : Executed strict p r seed w) :
    Expected p r ∧ ∃ t, Path p r seed w t ∧ Result p w t := by
  obtain ⟨args,a,v,b,t,_,init,env,expected,calls,kept,count⟩ := ok
  refine ⟨expected,t,fun _ _ _ _ _ => Flow.VM.execution_iff.mpr
    (Runs.bind_iff.mpr ⟨_,_,setup.mpr init,Runs.bind_iff.mpr
      ⟨_,_,(saved_iff strict).mpr env,replay calls⟩⟩),kept,count,?_⟩
  simp only [total calls,saved_size env,prepared_size init,work,Nat.add_assoc]

theorem checked : Verified strict p ↔ Checked p := by
  constructor
  · rintro ⟨listed,nonempty,run⟩
    exact ⟨listed,nonempty,fun _ _ _ pre zero => paths (run _ _ _ pre zero)⟩
  · rintro ⟨listed,nonempty,run⟩
    refine ⟨listed,nonempty,?_⟩
    intro r seed w pre zero
    obtain ⟨expected,t,path,_,count,_⟩ := run r seed w pre zero
    exact exact_run strict pre expected (Flow.VM.execution_iff.mp
      (path _ _ Unit Flow.Linear.expansion (fun _ _ _ => .blocked "unreachable Date body"))) count

theorem present (ok : Checked p) :
    ∃ r w t, Live r p.method w ∧ Path p r 0 w t ∧ t.heap.extra = 0 ∧ p.count = 0 := by
  have live := DateRealm.Example.live p.method (0 : Nat)
  obtain ⟨_,t,run,kept,count,_⟩ := ok.2.2 _ 0 _ live rfl
  exact ⟨_,_,t,live,run,kept.1,count.symm.trans kept.1⟩

def FilePath (input : String) (p : DateBrand.Program) (r : Realm) (seed : SymbolId) (w t : Store) :=
  ∀ (Q R A : Type) (exp : Flow.Expansion Store Q R) (k : Body Q R A),
    Flow.VM.Trace exp (Flow.VM.start
      ((decode lexAll parse input).bind fun ast =>
        (program ast r seed k).bind fun _ => .done ast) w) (Flow.VM.start (.done p) t)

theorem loaded {ts : Tokens} (read : lexAll input = .ok ts) (parsed : parse ts = some p)
    (path : Path p r seed w t) : FilePath input p r seed w t :=
  fun _ _ _ exp k => Flow.VM.execution_iff.mpr
    (Runs.bind_iff.mpr ⟨p,w,decode_iff.mpr ⟨ts,read,parsed,rfl⟩,
      Runs.bind_iff.mpr ⟨(),t,Flow.VM.execution_iff.mp (path _ _ _ exp k),.done⟩⟩)

theorem recovered {ts : Tokens} (read : lexAll input = .ok ts) (parsed : parse ts = some p)
    (file : FilePath input p r seed w t) : Path p r seed w t := by
  intro Q R A exp k
  obtain ⟨q,u,decode,run⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp (file Q R A exp k))
  obtain ⟨tokens,scan,ast,rfl⟩ := decode_iff.mp decode
  cases read.symm.trans scan
  cases parsed.symm.trans ast
  obtain ⟨⟨⟩,_,body,last⟩ := Runs.bind_iff.mp run
  cases last
  exact Flow.VM.execution_iff.mpr body

def Source (strict : Bool) (src : String) :=
  ∃ head input ts p, src = script strict (head ++ input) ∧ headerGrammar head = true ∧
    lexAll input = .ok ts ∧ parse ts = some p ∧
    p.method.listed = true ∧ p.calls.isEmpty = false ∧
    ∀ r seed w, Live r p.method w → w.heap.extra = 0 →
      Expected p r ∧ ∃ t, FilePath input p r seed w t ∧ Result p w t

theorem file : DateBrand.Pass strict src ↔ Source strict src := by
  constructor
  · rintro ⟨ts,p,⟨head,input,same,h,read⟩,parsed,ok⟩
    have ran := checked.mp ok
    refine ⟨head,input,ts,p,same,(headerOK_eq head).symm.trans h,read,parsed,ran.1,ran.2.1,?_⟩
    intro r seed w live zero
    obtain ⟨expected,t,path,post⟩ := ran.2.2 r seed w live zero
    exact ⟨expected,t,loaded read parsed path,post⟩
  · rintro ⟨head,input,ts,p,same,h,read,parsed,listed,nonempty,run⟩
    refine ⟨ts,p,⟨head,input,same,(headerOK_eq head).trans h,read⟩,
      parsed,checked.mpr ⟨listed,nonempty,?_⟩⟩
    intro r seed w live zero
    obtain ⟨expected,t,path,post⟩ := run r seed w live zero
    exact ⟨expected,t,recovered read parsed path,post⟩

end JsProof.JSCert.Registered.DateGate
