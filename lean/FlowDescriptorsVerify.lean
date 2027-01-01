import FlowDescriptorsEffect

/-!
verifyProperty snapshots the original descriptor, then checks value,
enumerability, writability and configurability in order. Restoration sees
the heap after the last check. A missing property requires undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 5000
namespace JsProof.Test262.Descriptors
open Values Objects DescriptorScripts
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next lift normal require inspect prepare)

variable {sys : Runtime} {h t u : Store} {strict helper : Bool}
  {x : V} {result : Objects.Completion V} {e : DescriptorScripts.Expr} {a : DescriptorScripts.Action}
variable {i : ObjectId} {k : Key} {original : Descriptor} {desc : Object} {undo : Bool}
  {obj key expected : V}

def restoreIf (undo : Bool) (i : ObjectId) (k : Key) (d : Descriptor) : Code Unit :=
  if undo then prepare (fun h => restore h i k d) else .done ()

def present (i : ObjectId) (k : Key) (d : Descriptor) (desc : Object) (undo : Bool) : Code Unit :=
  guarded (desc.properties.all supportedField) <|
  follow (prepare fun h => valueAt h i k d desc) <|
  follow (prepare fun h => checkEnumerable h i k d desc) <|
  follow (prepare fun h => checkWritable h i k d desc) <|
  follow (prepare fun h => checkConfigurable h i k d desc) <|
  restoreIf undo i k d

theorem restore_matches (undo : Bool) (i : ObjectId) (k : Key) (d : Descriptor) :
    Matches sys (restoreIf undo i k d) (fun h => if undo then restore h i k d else some h) := by
  cases undo with
  | true => exact Matches.prepared _
  | false => exact Matches.done

theorem present_matches (i : ObjectId) (k : Key) (d : Descriptor) (desc : Object) (undo : Bool) :
    Matches sys (present i k d desc undo) (fun h => verifyPresent h i k d desc undo) :=
  Matches.gate (desc.properties.all supportedField) <|
  Matches.thenDo (Matches.prepared (fun h => valueAt h i k d desc)) <|
  Matches.thenDo (Matches.prepared (fun h => checkEnumerable h i k d desc)) <|
  Matches.thenDo (Matches.prepared (fun h => checkWritable h i k d desc)) <|
  Matches.thenDo (Matches.prepared (fun h => checkConfigurable h i k d desc)) <|
  restore_matches undo i k d

theorem present_iff :
    Runs sys (present i k original desc undo) h () t ↔
    desc.properties.all supportedField = true ∧
      ∃ a b c d, valueAt h i k original desc = some a ∧
        checkEnumerable a i k original desc = some b ∧
        checkWritable b i k original desc = some c ∧
        checkConfigurable c i k original desc = some d ∧
        (if undo then restore d i k original else some d) = some t := by
  rw [present,guarded_iff]
  constructor
  · rintro ⟨ok,steps⟩
    obtain ⟨_,va,afterValue⟩ := follow_iff.mp steps
    obtain ⟨_,en,afterEnum⟩ := follow_iff.mp afterValue
    obtain ⟨_,wr,afterWrite⟩ := follow_iff.mp afterEnum
    obtain ⟨_,cf,endStep⟩ := follow_iff.mp afterWrite
    exact ⟨ok,_,_,_,_,Flow.ObjectEffect.prepare_iff.mp va,Flow.ObjectEffect.prepare_iff.mp en,
      Flow.ObjectEffect.prepare_iff.mp wr,Flow.ObjectEffect.prepare_iff.mp cf,
      (restore_matches _ _ _ _).mp endStep⟩
  · rintro ⟨ok,_,_,_,_,va,en,wr,cf,endStep⟩
    exact ⟨ok,follow_iff.mpr ⟨_,Flow.ObjectEffect.prepare_iff.mpr va,
      follow_iff.mpr ⟨_,Flow.ObjectEffect.prepare_iff.mpr en,
      follow_iff.mpr ⟨_,Flow.ObjectEffect.prepare_iff.mpr wr,
      follow_iff.mpr ⟨_,Flow.ObjectEffect.prepare_iff.mpr cf,
        (restore_matches _ _ _ _).mpr endStep⟩⟩⟩⟩⟩

def inspectOwn (h : Store) (obj key : V) : Option (ObjectId × Key × Option Descriptor) := do
  let i ← receiver h obj
  let o ← h.node i
  let k ← asKey key
  guard (accessible h i k)
  return (i,k,o.own k)

def verification (obj key expected : V) (undo : Bool) : Code Unit :=
  supply (fun h => inspectOwn h obj key) fun (i,k,found) =>
    match found,expected with
    | none,.primitive .undef => .done ()
    | some d,.object j => supply (fun h => h.node j) fun desc => present i k d desc undo
    | _,_ => .blocked "unexpected property or missing expectation object"

theorem verification_iff :
    Runs sys (verification obj key expected undo) h () t ↔ verify h obj key expected undo = some t := by
  rw [verification,supply,Runs.read_iff,verify,inspectOwn]
  cases receiver h obj with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | some i =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases h.node i with
    | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
    | some o =>
      simp only [Option.bind_some]
      cases asKey key with
      | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
      | some k =>
        simp only [Option.bind_some]
        cases accessible h i k with
        | false => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
        | true =>
          simp only [guard,ite_true,pure,Option.bind_some]
          cases o.own k with
          | none =>
            cases expected with
            | primitive d =>
              cases d <;> first | exact Matches.done | exact Matches.blocked _
            | _ => exact Matches.blocked _
          | some d =>
            cases expected with
            | object j =>
              exact Matches.lookup (fun s => s.node j)
                (fun desc => present_matches i k d desc undo)
            | _ => exact Matches.blocked _

end JsProof.Test262.Descriptors
