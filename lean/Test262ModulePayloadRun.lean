import Test262ModulePayloadLoad
import Test262IntrinsicTypeRules

/-!
CreateTextModule and CreateBytesModule produce a single default export.
The import host supplies decoded text or a private immutable block.
Use a pristine realm for the two ordinary prototype walks and a fixed
Uint8Array witness for the element count. Both attempted operations
are performed on the original block, in program order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModulePayload
open Objects Objects.ImmutableBuffer
open GeneratorMeta (V Store str)

def objectProto := 0
def typedProto := 1
def uint8Proto := 2
def bufferProto := 3
def bufferId := 4
def viewId := 5

def realm : Store := ⟨[
    {},{prototype := some objectProto},{prototype := some typedProto},
    {prototype := some objectProto},{prototype := some bufferProto},
    {prototype := some uint8Proto}],()⟩

-- Reuse the UTF-8 decoder without interpreting escapes in a text file.
def protect : List Char → List Char
  | [] => ['"']
  | '\\'::cs => '\\' :: '\\' :: protect cs
  | '"'::cs => '\\' :: '"' :: protect cs
  | '\n'::cs => '\\' :: 'n' :: protect cs
  | '\r'::cs => '\\' :: 'r' :: protect cs
  | c::cs => c :: protect cs

def stringValue (s : Values.Text) : V := .primitive (.text s)

theorem typeof_text (s : Values.Text) (calls : IntrinsicType.Callability) :
    IntrinsicType.typeOf calls (stringValue s) = str "string" := rfl

def block (xs : List UInt8) : Block := ⟨xs,true⟩
def display (xs : List UInt8) := view (block xs) viewId bufferId
def names := synthetic.exports.map Modules.Export.name

def textOK (s : String) (count : Option Nat) (expected : String) : Bool :=
  match Values.Text.quoted '"' (protect (bytes s)) with
  | some (units,[]) =>
    decide (IntrinsicType.typeOf (fun _ => false) (stringValue units) = str expected) &&
    decide (count = none ∨ count = some names.length)
  | _ => false

def ByteChecks.attempts (c : ByteChecks) (b : Block) : Bool :=
  match operate b (.resize c.resize) with
  | .typeError kept => decide (kept = b) && decide (operate kept .transfer = .typeError b)
  | .detached _ => false

def ByteChecks.accepts (c : ByteChecks) (xs : List UInt8) : Bool :=
  let a := display xs
  decide (Lineage.contains realm a.id uint8Proto = some true) &&
  decide (Lineage.contains realm a.buffer bufferProto = some true) &&
  decide (a.record.length = some c.elements) &&
  decide (a.size = c.size) &&
  decide ((block xs).immutable = c.immutable) &&
  decide (xs.map UInt8.toNat = c.contents) &&
  c.attempts (block xs)

structure Examined (c : ByteChecks) (xs : List UInt8) : Prop where
  viewBrand : Reach realm (display xs).id uint8Proto
  bufferBrand : Reach realm (display xs).buffer bufferProto
  count : (display xs).record.length = some c.elements
  size : (display xs).size = c.size
  immutable : (block xs).immutable = c.immutable
  contents : xs.map UInt8.toNat = c.contents
  resize : Effect (block xs) (.resize c.resize) (.typeError (block xs))
  transfer : Effect (block xs) .transfer (.typeError (block xs))

theorem examined {c xs} (ok : ByteChecks.accepts c xs = true) : Examined c xs := by
  simp only [ByteChecks.accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩,g⟩,_⟩ := ok
  exact ⟨(Lineage.contains_iff a).mp rfl,(Lineage.contains_iff b).mp rfl,d,e,f,g,
    .missingMaximum,.protectedData rfl⟩

theorem Examined.dimensions {c xs} (ok : Examined c xs) :
    c.elements = xs.length ∧ c.size = xs.length ∧ c.immutable = true := by
  refine ⟨Option.some.inj (ok.count.symm.trans ((display xs).length)),?_,ok.immutable.symm⟩
  rw [← ok.size]
  exact Nat.mul_one xs.length

private theorem splitAtByte (xs : List UInt8) (i : Nat) (inside : i < xs.length) :
    ∃ before after, xs.map UInt8.toNat = before ++ (xs[i].toNat :: after) ∧
      before.length = i := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨[],_,rfl,rfl⟩
    | succ i =>
      obtain ⟨before,after,eq,len⟩ := ih i (Nat.lt_of_succ_lt_succ inside)
      refine ⟨x.toNat :: before,after,?_,congrArg Nat.succ len⟩
      rw [List.map_cons,eq]
      rfl

theorem Examined.read {c xs} (ok : Examined c xs) (i : Nat) (inside : i < xs.length)
    (little : Bool) (h : DataViews.Bytes) :
    ∃ before after, c.contents = before ++
      (((display xs).span little i).read (bytesAt (block xs) bufferId h) :: after) ∧
      before.length = i := by
  rw [← ok.contents]
  change ∃ before after, xs.map UInt8.toNat = before ++
    (((view (block xs) viewId bufferId).span little i).read
      (bytesAt (block xs) bufferId h) :: after) ∧ before.length = i
  rw [byte_read _ _ _ _ _ _ inside]
  exact splitAtByte xs i inside

def observes : Input → Checks → Bool
  | .text s,.text n expected => textOK s n expected
  | .bytes xs,.bytes c => c.accepts xs
  | _,_ => false

inductive Observed : Input → Checks → Prop where
  | text : Values.Text.Characters '"' (protect (bytes s)) units [] → units.Valid →
      IntrinsicType.typeOf (fun _ => false) (stringValue units) = str expected →
      (n = none ∨ n = some names.length) → Observed (.text s) (.text n expected)
  | bytes : Examined c xs → Observed (.bytes xs) (.bytes c)

theorem observed {input checks} (ok : observes input checks = true) : Observed input checks := by
  cases input <;> cases checks <;> try contradiction
  · rename_i s count expected
    rw [observes,textOK] at ok
    cases decoded : Values.Text.quoted '"' (protect (bytes s)) with
    | none => rw [decoded] at ok; contradiction
    | some pair =>
      rcases pair with ⟨units,_ | rest⟩
      · simp only [decoded,Bool.and_eq_true,decide_eq_true_eq] at ok
        exact .text (Values.Text.quoted_iff.mp decoded).2
          (Values.Text.quoted_valid decoded) ok.1 ok.2
      · rw [decoded] at ok; contradiction
  · exact .bytes (examined ok)

end JsProof.Test262.ModulePayload
