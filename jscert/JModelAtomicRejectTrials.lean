import JModelAtomicGate
import Test262AtomicReject

/-!
All four noninteger element kinds are tested at each factory. Supply
an arbitrary index hook and arbitrary follow-up operation to every
attempt. A rejection leaves their complete state untouched.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicRejectTrials
open Test262 Test262.AtomicReject
open AtomicAccess (Request Location Fault)
open TypedArrayFamily (Factory)
open Objects.TypedArrays (Element)
open Flow.Linear (Code)
open AsyncMachine (Ends)
abbrev Position := Factory × Element
abbrev Message := Factory × Element × Values.Text
abbrev Resume (S A : Type) := Location → Code S (Except Fault A)
variable {S A : Type} {z : Position}

theorem mapped {e : Element} {f : Factory} {es : List Element}
    (mem : (f,e) ∈ es.map (fun j => (f,j))) : e ∈ es := by
  induction es with
  | nil => cases mem
  | cons a es ih =>
    rw [List.map_cons] at mem
    cases mem with
    | head => exact .head _
    | tail _ rest => exact .tail _ (ih rest)

theorem roster {fs : List Factory}
    (mem : z ∈ fs.flatMap (fun f => elements.map (fun e => (f,e)))) :
    z.1 ∈ fs ∧ z.2 ∈ elements := by
  induction fs with
  | nil => cases mem
  | cons f fs ih =>
    rw [List.flatMap_cons,List.mem_append] at mem
    rcases mem with m | m
    · have eq : z.1 = f := by
        generalize elements = es at m
        induction es with
        | nil => cases m
        | cons e es next =>
          rw [List.map_cons] at m
          cases m with
          | head => rfl
          | tail _ h => exact next h
      obtain ⟨a,b⟩ := z
      change a = f at eq
      subst a
      exact ⟨.head _,mapped m⟩
    · obtain ⟨a,b⟩ := ih m
      exact ⟨.tail _ a,b⟩

def trials (p : AtomicReject.Program) (req : Request S) (resume : Resume S A) :
    List Position → Code S (List Message)
  | [] => .done []
  | (f,e)::xs => (AtomicGate.perform p.op (target e f) req resume).bind fun
      | .error .typeError =>
        (trials p req resume xs).bind fun tail => .done ((f,e,p.diagnostic e)::tail)
      | _ => .blocked "expected a receiver TypeError"

theorem stopped (p : AtomicReject.Program) (req : Request S) (resume : Resume S A)
    (f : Factory) {e : Element} (m : e ∈ elements) (s : S) :
    Ends (AtomicGate.perform p.op (target e f) req resume) s (.error .typeError) s :=
  AtomicGate.halts (by rw [AtomicAccess.access,rejects p.op m f]) resume

theorem walk (p : AtomicReject.Program) (req : Request S) (resume : Resume S A)
    {xs : List Position} (valid : ∀ z ∈ xs, z.2 ∈ elements) (s : S) :
    Ends (trials p req resume xs) s
      (xs.map (fun (f,e) => (f,e,p.diagnostic e))) s := by
  induction xs with
  | nil => exact AsyncMachine.relation.mpr .done
  | cons pos rest ih =>
    obtain ⟨f,e⟩ := pos
    rw [trials,List.map_cons]
    exact AsyncMachine.bind.mpr ⟨_,_,stopped p req resume f (valid _ (.head _)) s,
      AsyncMachine.bind.mpr ⟨_,_,ih (fun _ m => valid _ (.tail _ m)),
        AsyncMachine.relation.mpr .done⟩⟩

end JsProof.JSCert.Registered.AtomicRejectTrials
