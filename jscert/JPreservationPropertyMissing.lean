import JPreservationPropertyTable

/-!
An admitted global variable cannot alias a name defined on the initial
object or its prototype, or the implicit arguments binding. This check is
performed once on the name. Subsequent executions may find an own property
on the current global, so the current observation is a separate premise.
-/
namespace JsProof.JSCert.Typed.Invariant.Property
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

open JsProof.JSCert.Source
open Local (Response Query)
open Script.Global (method has_method DescriptorAt own_known atom_clean text_clean bit_out)
variable {word : Values.Text} {base : Objects.Value} {w enum conf : Bool}
  {addr : E .t_object_loc} {key : E .t_string}

open Script.Global (six false_bit)
variable {post : St} {val : E .t_value} {b : E .t_bool}

variable {item : Objects.Value} {obj : Objects.Object} {c : T}
open Objects (Descriptor)
open Objects.Properties (Fields)

open Script.Global (at_spec_env_record_has_binding at_spec_env_record_has_binding_1)
open Local (Place Asked)
variable {provide bit : Bool}

open Script
open Script.Global (arguments spelling globalLoc globalEnv_clean OrdinaryHas Vacant ChainMiss)

def admits (word : Values.Text) : Bool :=
  decide (word ≠ arguments) &&
  (readOwn initial (loc 21) (.string word)).isNone &&
  (readOwn initial (loc 61) (.string word)).isNone

theorem admitted : admits word = true ↔ word ≠ arguments ∧
    readOwn initial (loc 21) (.string word) = none ∧
    readOwn initial (loc 61) (.string word) = none := by
  simp only [admits,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,and_assoc]

theorem vacant_at {arg : Values.Text} (known : Vacant s l arg)
    (methods : ∀ k, slot (getObj t l) k = slot (getObj s l) k)
    (body : ∃ o, (getObj t l).atN 0 = .obj o)
    (miss : readOwn t l (.string word) = none) : Vacant t l word := by
  refine ⟨⟨known.valid,?_,(methods _).trans known.getOwn⟩,(methods _).trans known.get⟩
  obtain ⟨o,found⟩ := body
  unfold readOwn at miss
  rw [found] at miss
  exact ⟨o,found,miss⟩

theorem Table.missing (h : Table st) (vacant : readOwn initial (loc 61) (.string word) = none)
    (miss : readOwn st.val root.val (.string word) = none) :
    ChainMiss st.val word root.val := by
  have tests := Global.initial_checks
  simp only [Bool.and_eq_true,T.beq_iff] at tests
  obtain ⟨here,first⟩ := Global.read_key tests.1.1
  obtain ⟨base,last⟩ := Global.read_key tests.1.2
  obtain ⟨o,c,m,r,_,_⟩ := h.heap
  have live : (getObj st.val (loc 21)).atN 0 = .obj o := by
    change (getObj st.val root.val).atN 0 = .obj o
    rw [r.found]; rfl
  refine .next (vacant_at here h.slots ⟨o,live⟩ miss) ((h.slots _).trans first) (.root ?_ ?_)
  · obtain ⟨obj,found,_⟩ := base.object
    exact vacant_at base (fun k => congrArg (fun o => slot o k) h.proto)
      ⟨obj,(congrArg (fun o => o.atN 0) h.proto).trans found⟩
      (by unfold readOwn; rw [h.proto]; exact vacant)
  · exact (congrArg (fun o => slot o "object_proto_") h.proto).trans last

theorem Table.arguments_missing (h : Table st) :
    Asked cfg st cx globalEnv (units arguments) false := by
  have checks := Global.initial_checks
  simp only [Bool.and_eq_true] at checks
  have chain := h.missing (vacant_read (Global.read_key checks.1.2).1) h.absent
  have actual := Global.identifier_exists cfg cx h.state chain h.readable.has spelling
  refine ⟨⟨_,_,?_,Global.notFound_result h.state,actual⟩,
    fun run code => Global.identifier_missing h.state chain h.readable.has run code⟩
  change op {} _ [globalLoc.val,F.lit19.val] = _
  rw [Global.location,spelling]
  exact node_eq r706 (both_ok globalEnv_clean (text_clean _))

end JsProof.JSCert.Typed.Invariant.Property
