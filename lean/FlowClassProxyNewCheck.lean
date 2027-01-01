import FlowClassProxyNewMeta
import FlowGeneratorMetaProbe

/-! Descriptor checks execute on the function heap, retaining the
    updated descriptors without rewriting the proxy slots. A failed
    proxy construction is reported with its specific failure cause. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyCreate.NewFlow
open Objects
open GeneratorMeta (V key str flag)
open Flow.Linear (effect sequence fetch insist emit machine)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def core : Flow.Linear.Cell World GeneratorMeta.World where
  get := World.core
  put s t := {s with core := t}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def probe (r : Ref) (k : Key) (q : Probe) : Code (ObjectId × Descriptor) :=
  (resolve r).bind fun
  | .revoker i =>
    (revokerId i).bind fun id =>
    (core.embed (GeneratorMetaComposition.probe id k q)).bind fun d =>
    .done (id,d)
  | _ => .blocked "not a revoker function"

def unpackProbe (out : ObjectId × Descriptor × World) : (ObjectId × Descriptor) × World :=
  ((out.1,out.2.1),out.2.2)

theorem probe_effect (r k q s) :
    effect (probe r k q) s = (verify s r k q).map unpackProbe := by
  have hit := resolved r s
  unfold Reads at hit
  rw [probe,sequence,hit,verify]
  cases s.resolve r with
  | none => rfl
  | some v =>
    cases v with
    | revoker i =>
      have seen := revoker_id i s
      unfold Reads at seen
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,seen]
      cases s.revokerId i with
      | none => rfl
      | some id =>
        dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
        rw [sequence,Flow.Linear.Cell.embedded,GeneratorMetaComposition.probe_eq]
        dsimp only [core]
        cases q.run s.core id k <;> rfl
    | _ => rfl

theorem probe_frame {r k q s out t} (ran : Flow.Runs machine (probe r k q) s out t) :
    t.cells = s.cells ∧ t.vars = s.vars := by
  rw [Flow.Linear.runs_iff,probe_effect] at ran
  cases eq : verify s r k q with
  | none => rw [eq] at ran; cases ran
  | some result =>
    rw [eq,Option.map_some] at ran
    rw [verify] at eq
    obtain ⟨v,_,eq⟩ := GeneratorMeta.unpack eq
    cases v <;> try cases eq
    obtain ⟨id,_,eq⟩ := GeneratorMeta.unpack eq
    obtain ⟨⟨d,world⟩,_,eq⟩ := GeneratorMeta.unpack eq
    cases eq
    cases ran
    exact ⟨rfl,rfl⟩

def expression : Expression → Code Reply
  | .inspect kind r => (inspect r kind).bind fun v => .done (.ok v)
  | .read r k => load r k
  | .invoke r construct => invokeRef r construct
  | .order r xs i j => (order r xs i j).bind fun v => .done (.ok v)
  | .create c => (request c).bind fun
    | .error e => .done (.error e)
    | .ok _ => .blocked "expected a construction error"

theorem evaluated (e s) : effect (expression e) s = evaluate s e := by
  cases e with
  | inspect k r =>
    rw [expression,evaluate]
    exact (inspect_effect r k s).then_do fun _ => rfl
  | order r xs i j =>
    rw [expression,evaluate]
    exact (order_effect r xs i j s).then_do fun _ => rfl
  | read => exact load_effect ..
  | invoke => exact invoke_effect ..
  | create c =>
    rw [expression,sequence,request_effect,evaluate]
    cases create s c with
    | none => rfl
    | some out => cases out <;> rfl

end JsProof.Test262.ProxyCreate.NewFlow
