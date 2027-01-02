import JModelModulePayloadRead

/-!
Text retains its decoded code units. Byte import observes the actual
immutable buffer, including aliasing between a failed resize and the
subsequent transfer. The arbitrary host world used to parse the files
is preserved before the typed module instantiates its own storage.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Payload
open Test262 Test262.ModulePayload
open Objects.ImmutableBuffer
open Flow (System Runs Plan)

variable {Q R : Type} {sys : System Block Q R} {b t : Block} {r : Request}
  {xs : List UInt8} {c : ByteChecks} {input : ModulePayload.Input} {checks : Checks}

def expectFailure (r : Request) : Plan Block Q R Unit :=
  .action (fun h => match operate h r with
    | .typeError retained => some ((),retained)
    | .detached _ => none) "unexpected buffer transfer"

theorem failure_iff :
    Runs sys (expectFailure r) b () t ↔ Effect b r (.typeError t) := by
  rw [expectFailure,Runs.action_iff,← operation_iff]
  cases operate b r <;> simp

def rejectBoth (n : Nat) : Plan Block Q R Unit :=
  (expectFailure (.resize n)).bind fun _ => expectFailure .transfer

theorem reject_iff {n} : Runs sys (rejectBoth n) b () t ↔
    Effect b (.resize n) (.typeError b) ∧ Effect b .transfer (.typeError t) := by
  rw [rejectBoth,Runs.bind_iff]
  constructor
  · rintro ⟨_,h,resize,transfer⟩
    cases failure_iff.mp resize with
    | missingMaximum => exact ⟨.missingMaximum,failure_iff.mp transfer⟩
  · rintro ⟨resize,transfer⟩
    exact ⟨(),b,failure_iff.mpr resize,failure_iff.mpr transfer⟩

def Bytes (sys : System Block Q R) (xs : List UInt8) (c : ByteChecks) :=
  Objects.Reach realm (display xs).id uint8Proto ∧
  Objects.Reach realm (display xs).buffer bufferProto ∧
  (display xs).record.length = some c.elements ∧
  (display xs).size = c.size ∧ (block xs).immutable = c.immutable ∧
  xs.map UInt8.toNat = c.contents ∧
  Runs sys (rejectBoth c.resize) (block xs) () (block xs)

theorem bytes_iff : Bytes sys xs c ↔ Examined c xs := by
  rw [Bytes,reject_iff]
  constructor
  · rintro ⟨a,b,d,e,f,g,h,i⟩
    exact ⟨a,b,d,e,f,g,h,i⟩
  · intro h
    exact ⟨h.viewBrand,h.bufferBrand,h.count,h.size,h.immutable,h.contents,h.resize,h.transfer⟩

theorem at_index (h : Bytes sys xs c) (i : Nat) (inside : i < xs.length)
    (little : Bool) (other : Objects.DataViews.Bytes) :
    ∃ before after, c.contents = before ++
      (((display xs).span little i).read (bytesAt (block xs) bufferId other) :: after) ∧
      before.length = i :=
  (bytes_iff.mp h).read i inside little other

def Observation (sys : System Block Q R) : ModulePayload.Input → Checks → Prop
  | .text s,.text n wanted =>
    ∃ units, Values.Text.quoted '"' (protect (bytes s)) = some (units,[]) ∧
      IntrinsicType.typeOf (fun _ => false) (stringValue units) = GeneratorMeta.str wanted ∧
      (n = none ∨ n = some names.length)
  | .bytes data,.bytes c => Bytes sys data c
  | _,_ => False

theorem observed_iff : Observation sys input checks ↔ Observed input checks := by
  constructor
  · intro h
    cases input <;> cases checks <;> try exact False.elim h
    · obtain ⟨units,parsed,kind,count⟩ := h
      exact .text (Values.Text.quoted_iff.mp parsed).2 (Values.Text.quoted_valid parsed) kind count
    · exact .bytes (bytes_iff.mp h)
  · intro h
    cases h with
    | text chars _ kind count =>
      exact ⟨_,Values.Text.quoted_iff.mpr ⟨.inr rfl,chars⟩,kind,count⟩
    | bytes data => exact bytes_iff.mpr data

def GraphObservation (sys : System Block Q R) (s : Block)
    (k : ModulePayload.Kind) (files : List Modules.File) : Prop :=
  ∃ p, PayloadRead.Decoded sys s k files p s ∧
    Modules.fileFormat p.root = some .javascript ∧ p.root ≠ p.owner ∧ p.input.kind = k ∧
    Modules.admissible p.record = true ∧ Modules.Links p.database p.root .ready ∧
    Modules.Resolves p.database p.goal p.target ∧ Observation sys p.input p.entry.checks

theorem file (sys : System Block Q R) (s : Block) {k : ModulePayload.Kind} {files} :
    ModulePayload.Pass k files ↔ GraphObservation sys s k files := by
  unfold GraphObservation
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,PayloadRead.decoded_iff.mpr ⟨h.parsed,rfl⟩,h.root,h.distinctNames,h.typeTag,h.valid,
      h.linked,h.bound,observed_iff.mpr h.result⟩
  · rintro ⟨p,parsed,root,different,typeTag,valid,linked,bound,result⟩
    exact ⟨p,(PayloadRead.decoded_iff.mp parsed).1,root,separate p,different,typeTag,valid,linked,
      bound,observed_iff.mp result⟩

end JsProof.JSCert.Registered.Payload
