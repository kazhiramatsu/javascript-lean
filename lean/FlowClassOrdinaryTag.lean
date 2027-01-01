import FlowObjectEffect
import ObjectTag

/-! Compile Object.prototype.toString with a supplied [[Get]]. The
    fallback tag is computed from internal slots before the effectful
    lookup. A getter may replace those slots, throw, or return a special
    tag. Every path keeps its post-get heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.OrdinaryTag
open Objects (Heap ObjectId Key)
open Objects.Tagging (Operations surround ascii builtin render tagKey)
open ObjectEffect (Code)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}

abbrev Reader (S Q R : Type) := ObjectId → Key → Objects.Value → Code S Q R Objects.Value

def Reads (sys : System (Heap S) Q R) (ops : Operations S) (read : Reader S Q R) : Prop :=
  ∀ i k v, Implements sys (read i k v) (fun h => ops.get h i k v)

def fallback (ops : Operations S) (read : Reader S Q R) (i : ObjectId) :
    Code S Q R Objects.Value :=
  .read fun h =>
  match Objects.Arrays.classify ops.brands h (.object i) h.nodes.length with
  | some .typeError => .done .typeError
  | some (.normal b) =>
    let text := builtin b (ops.slots h i)
    (read i tagKey (.object i)).bind fun result =>
      .read fun t =>
      let pair := Objects.Outcome.map (render text) (result,t)
      .write pair.2 (.done pair.1)
  | _ => .blocked "unknown array brand"

variable {ops : Operations S} {read : Reader S Q R}

theorem fallback_iff (ok : Reads sys ops read) (i) :
    Implements sys (fallback ops read i) (fun h => Objects.Tagging.finish ops h i) := by
  intro h a t
  dsimp only
  rw [fallback,Runs.read_iff,Objects.Tagging.finish]
  cases Objects.Arrays.classify ops.brands h (.object i) h.nodes.length with
  | none => exact Implements.blocked _
  | some c =>
    cases c with
    | typeError => exact Implements.done _
    | throwValue => exact Implements.blocked _
    | normal b =>
      exact ObjectEffect.map (ok i tagKey (.object i))
        (Objects.Outcome.map (render (builtin b (ops.slots h i))))

def compile (ops : Operations S) (read : Reader S Q R) (v : Objects.Value) :
    Code S Q R Objects.Value :=
  if v = .undef then .done (.normal (surround (ascii "Undefined")))
  else if v = .primitive .null then .done (.normal (surround (ascii "Null")))
  else (ObjectEffect.lift (fun h => Objects.Lineage.coerce ops.realm h v)).bind fun
    | .normal i => fallback ops read i
    | _ => .blocked "missing object wrapper"

theorem compiled (ok : Reads sys ops read) (v) :
    Implements sys (compile ops read v) (fun h => Objects.Tagging.run ops h v) := by
  intro h a t
  dsimp only
  rw [compile,Objects.Tagging.run]
  by_cases undef : v = .undef
  · rw [ite_eq_left undef,ite_eq_left undef]
    exact Implements.done _
  rw [ite_eq_right undef,ite_eq_right undef]
  by_cases null : v = .primitive .null
  · rw [ite_eq_left null,ite_eq_left null]
    exact Implements.done _
  rw [ite_eq_right null,ite_eq_right null]
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨c,u,cast,last⟩
    have recast := (ObjectEffect.atomic _).mp cast
    rw [recast]
    cases c with
    | normal i => exact (fallback_iff ok i).mp last
    | _ => cases last
  · cases cast : Objects.Lineage.coerce ops.realm h v with
    | none => intro bad; cases bad
    | some pair =>
      rcases pair with ⟨c,u⟩
      cases c with
      | normal i => exact fun h => ⟨_,_,(ObjectEffect.atomic _).mpr cast,(fallback_iff ok i).mpr h⟩
      | _ => intro bad; cases bad

theorem described {e : Expansion (Heap S) Q R} (ok : Reads (plain e) ops read)
    {v h answer t} (valid : Objects.Tagging.Ordered ops h v) :
    VM.Trace e (VM.start (compile ops read v) h) (VM.start (.done answer) t) ↔
      Objects.Tagging.Describes ops h v (answer,t) :=
  VM.execution_iff.trans ((compiled ok v).trans (Objects.Tagging.run_iff valid))

end JsProof.Flow.OrdinaryTag
