import Test262LegacyAccessorsProxy

/-!
ToPropertyKey with string hint. Zero is reserved for @@toPrimitive.
Permit a user-provided own toString on an ordinary receiver. Avoid an
implicit fallback to unmodelled built-in toString behavior.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.LegacyAccessors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Legacy (Method Side)
open ObjectLineage (globalId objectParent functionParent)
open ObjectBox (Brand)

def keyOps : Conversion.Operations State where
  get := fun h i k => Objects.get call h i k (.object i) h.nodes.length
  callable := fun h v => match v with | .object i => callable h i | _ => false
  call := fun h fn receiver args => do
    let .object id := fn | none
    invoke id receiver args h

def convertible (h : World) : V → Bool
  | .object id =>
    ordinaryPath h id h.nodes.length &&
      ((h.node id).bind (fun o => o.own Conversion.toStringKey)).any fun d =>
        match d with
        | .data (.object fn) .. => (body h fn).isSome
        | _ => false
  | _ => true

def rendered : V → Option Key
  | .symbol i => some (.symbol i)
  | v => do
    let k := Key.string (← ObjectBox.text v)
    guard (userField k)
    return k

def propertyKey (h : World) (v : V) : Option (Outcome State Key) := do
  guard (convertible h v)
  let result ← Conversion.Exotic.run keyOps 0 h (some .string) v
  result.bind fun value t => do return (.normal (← rendered value),t)

def operations : Legacy.Operations State := Legacy.proxies traps realm callable propertyKey

variable {h t : World} {v : V} {k : Key}

theorem converted (ok : propertyKey h v = some (.normal k,t)) :
    convertible h v = true ∧ ∃ primitive,
      Conversion.Exotic.Converts keyOps 0 h (some .string) v (.normal primitive,t) ∧
      rendered primitive = some k := by
  rw [propertyKey] at ok
  obtain ⟨_,valid,ok⟩ := unpack ok
  obtain ⟨⟨r,s⟩,ran,ok⟩ := unpack ok
  cases r with
  | normal x =>
    obtain ⟨y,result,done⟩ := unpack ok
    cases done
    exact ⟨guarded valid,x,Conversion.Exotic.run_iff.mp ran,result⟩
  | _ => cases ok

theorem thrown_key {e : V} (ok : propertyKey h v = some (.throwValue e,t)) :
    Conversion.Exotic.Converts keyOps 0 h (some .string) v (.throwValue e,t) := by
  rw [propertyKey] at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨r,s⟩,ran,ok⟩ := unpack ok
  cases r with
  | typeError => cases ok
  | normal x => obtain ⟨_,_,bad⟩ := unpack ok; cases bad
  | throwValue => cases ok; exact Conversion.Exotic.run_iff.mp ran
end JsProof.Test262.LegacyAccessors
