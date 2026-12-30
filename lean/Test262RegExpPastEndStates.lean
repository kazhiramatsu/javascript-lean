import ObjectRegExpOffset
import ObjectRegExpEntry
import Test262RegExpTemplateFactory

/-! Three separate literal identities, in order. The accepted source
patterns differ only in the global and sticky flags. Each initializes
its own lastIndex by an ordinary strict write. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpPastEnd
open Objects
open Values (Text Number)
open StringScripts (World State getter)
open RegExpExec (execKey lastKey)
open RegExpCore (Code)
open RegExpTemplate (text)
open ArraySearch (toLength truncate)
open RegExpConstructor (raw ready Initialized)

inductive Site where
  | g | y | gy
  deriving DecidableEq, Lean.ToExpr, Repr

def Site.flags : Site → Text
  | .g => [103]
  | .y => [121]
  | .gy => [103,121]

def Site.code (s : Site) : Code :=
  ⟨.one ⟨[.atom (.dot false)],false⟩,0,s.flags.contains 103,s.flags.contains 121,false⟩

def compile (pat flags : Text) : Option Code :=
  if pat = [46] then
    match flags with
    | [103] => some Site.g.code
    | [121] => some Site.y.code
    | [103,121] => some Site.gy.code
    | _ => none
  else none

def factory := {RegExpTemplate.factory with accepts := fun s f => (compile s f).isSome}
def initial := RegExpTemplate.initial
def Site.id : Site → ObjectId
  | .g => initial.nodes.length
  | .y => initial.nodes.length + 1
  | .gy => initial.nodes.length + 2

def slots (i : ObjectId) :=
  if i = Site.g.id then some Site.g.code
  else if i = Site.y.id then some Site.y.code
  else if i = Site.gy.id then some Site.gy.code
  else none

def number (v : Number) := Objects.Value.primitive (.number v)
def instanceOf (v : Number) : Object :=
  {prototype := some StringFlags.prototype,
   properties := [(lastKey,.data (number v) true false false)]}

def realm (tail : List Object) (g y gy : Number) : World :=
  {initial with nodes := initial.nodes ++ [instanceOf g,instanceOf y,instanceOf gy] ++ tail}

def stable (tail : List Object) := realm tail .posZero .posZero .posZero

def base := stable []

theorem compiled (p : Site) :
    compile [46] p.flags = some p.code ∧ slots p.id = some p.code ∧ p.code.stateful = true := by
  cases p <;> exact ⟨rfl,rfl,rfl⟩

structure Created (p : Site) (h t : World) : Prop where
  reference : RegExpMatch.Resolved h (RegExpTemplate.path true)
  absence : h.node p.id = none
  inserted : h.allocate StringFlags.literal = (p.id,t)
  slot : slots p.id = compile [46] p.flags
  initialized : Initialized factory (h.allocate (raw StringFlags.prototype)).2 p.id
    (text [46]) p.flags (.normal (ready p.id [46] p.flags),t)

theorem created {p : Site} {h t : World}
    (ref : RegExpMatch.Resolved h (RegExpTemplate.path true))
    (alloc : h.allocate StringFlags.literal = (p.id,t))
    (size : p.id = h.nodes.length) : Created p h t := by
  have empty := h.allocate_fresh StringFlags.literal
  rw [alloc] at empty
  refine ⟨ref,empty,alloc,(compiled p).2.1.trans (compiled p).1.symm,?_⟩
  have allowed : factory.accepts [46] p.flags = true := by cases p <;> rfl
  have flags : Strings.allowed p.flags = true := by cases p <;> rfl
  have first := Strings.coerce_iff.mp (Strings.MatchCreation.primitive
    (s := [46]) rfl factory.strings (h.allocate (raw StringFlags.prototype)).2)
  have second := Strings.coerce_iff.mp (Strings.MatchCreation.primitive
    flags factory.strings (h.allocate (raw StringFlags.prototype)).2)
  have initialized := RegExpConstructor.set_zero h StringFlags.prototype getter 2
  change h.allocate (RegExpConstructor.complete StringFlags.prototype) = (p.id,t) at alloc
  rw [alloc] at initialized
  rw [size]
  exact .normal (a := [46]) first (.normal second ⟨allowed,.normal initialized rfl⟩)

theorem fresh :
    ∃ a b, Created .g initial a ∧ Created .y a b ∧ Created .gy b base := by
  let a := (initial.allocate StringFlags.literal).2
  let b := (a.allocate StringFlags.literal).2
  refine ⟨a,b,created (RegExpMatch.resolved rfl) rfl rfl,
    created (RegExpMatch.resolved rfl) rfl rfl,created (RegExpMatch.resolved rfl) rfl rfl⟩

end JsProof.Test262.RegExpPastEnd
