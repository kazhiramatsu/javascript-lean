import Test262RegExpMatchFields

/-! Initializers are evaluated before the catch starts. Built-in
selection, including a poisoned @@match getter, is run by the ordinary
constructor. The separate species function explicitly throws. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatchError
open Objects
open Values (Text)
open RegExpMatch
open StringScripts (World Member getter)
open RegExpMatchReject (put)
open SpeciesConstructor (ctorKey)

def raise : Member := .method ⟨none,.raise⟩

-- This body is deliberately opaque. Its unbound tick cannot execute,
-- so a successful certificate cannot rely on a fabricated return.
def opaqueBody : StringScripts.Body := ⟨some "#unsupported",.raise⟩

theorem unreachable {h : World} (missing : h.extra.binding "#unsupported" = none) :
    StringScripts.invoke opaqueBody (h : World) = none := by
  rw [StringScripts.invoke,opaqueBody]
  dsimp only
  rw [StringScripts.bump,missing]
  rfl

def throwing : Fields :=
  [(Conversion.valueOfKey,raise),(Conversion.toStringKey,raise)]

def poison : Fields :=
  [(Conversion.valueOfKey,.method opaqueBody),(Conversion.toStringKey,raise)]

inductive Change where
  | getConstructor | getSpecies | getFlags
  | callSpecies | number | flags
  deriving Lean.ToExpr

inductive Input where
  | borrowed (matchGetter : Bool) (s : Text)
  | subject (p : Pattern)
  | direct (p : Pattern) (change : Change) (s : Text)
  deriving Lean.ToExpr

structure Program where
  input : Input
  harness : Bool
  deriving Lean.ToExpr

def build : Callback Unit := fun _ h _ _ =>
  let (e,t) := h.allocate (StringScripts.proto 6)
  some (.throwValue (.object e),t)

theorem throws (h : World) (i : ObjectId) (f : Text) (j : ObjectId) :
    ∃ e t, build () h j (args i f) = some (.throwValue (.object e),t) ∧
      h.node e = none ∧ t.node e = some (StringScripts.proto 6) :=
  ⟨_,_,rfl,h.allocate_fresh (StringScripts.proto 6),h.node_allocate (StringScripts.proto 6)⟩

def plain (poisonMatch : Bool) : Option (Site Unit) := do
  let r := borrowedBase
  if poisonMatch then
    if resolve r.heap (symbol "match" Symbols.Constant.matching.id) then
      let (i,t) := raising r StringScripts.matchKey
      return ⟨t,none,i,true,none⟩
    else none
  else
    let (i,t) ← fields r.heap [(Conversion.toStringKey,raise)]
    return ⟨{r with heap := t},none,i,true,none⟩

def effect (p : Pattern) (c : Change) : Option (Site Unit) := do
  let r := (literal []).2
  match c with
  | .getConstructor => return regular p (← StringFlags.define r literalId ctorKey (.getter .error))
  | .getFlags => return regular p (← StringFlags.define r literalId Strings.Protocol.flags (.getter .error))
  | .getSpecies =>
    if resolve r.heap RegExpMatchReject.speciesKey then
      let (i,u) := raising r StringMatchIterator.species
      let h ← put u.heap literalId ctorKey (.object i)
      return regular p {u with heap := h}
    none
  | .number =>
    let (i,t) ← fields r.heap [(Conversion.valueOfKey,raise)]
    let u ← put t literalId RegExpExec.lastKey (.object i)
    return regular p {r with heap := u}
  | .flags => return regular p (← defineFlags r poison)
  | .callSpecies => withFunction p r ()

def prepare : Input → Option (Site Unit × Objects.Value)
  | .borrowed yes s => do return (← plain yes,.primitive (.text s))
  | .direct p c s => do return (← effect p c,.primitive (.text s))
  | .subject p => do
    let (i,h) ← fields initial.heap throwing
    let (j,t) := StringFlags.create {initial with heap := h} []
    return (⟨t,some p,j,false,none⟩,.object i)

end JsProof.Test262.RegExpMatchError
