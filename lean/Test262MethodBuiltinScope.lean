import Test262MethodBuiltinRead

/-!
Use the ordinary Script object record to initialize a fresh var.
JSON.parse and the global parse alias have the same property key
but different owners. Initializing the alias must not replace the
method on the JSON object. The argument below uses the actual store.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.MethodBuiltin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii)
open TemporalBuiltin (Target Paths Parents ValueSlot PrototypeSlot)
open IntrinsicOwn (HasSlot slot Reads Published)
open IntrinsicType (Callability)
open TopLevel (Env)

def aliasKey := key "parse"

def Declared {S : Type} (h : Heap S) (gl : ObjectId) (p : Program) : Prop :=
  p.alias = true → HasSlot h gl aliasKey (slot .undef)

def Assigned {S : Type} (h t : Heap S) (gl i : ObjectId) (p : Program) : Prop :=
  if p.alias then Published h t gl aliasKey (.object i) ∧ Reads t gl aliasKey (.object i)
  else t = h

theorem script_var (g : Object) (fresh : g.own aliasKey = none) (ext : g.extensible = true)
    (strict : Bool) (i : ObjectId) :
    ∃ a b, (Env.mk g []).declare (.script strict) aliasKey .variable = some a ∧
      a.read (.script strict) aliasKey = some .undef ∧
      a.target.own aliasKey = some (slot .undef) ∧
      a.assign (.script strict) aliasKey (.object i) = some b ∧
      b.read (.script strict) aliasKey = some (.object i) ∧
      b.target.own aliasKey = some (slot (.object i)) ∧ b.target.prototype = g.prototype ∧
      ∀ k, k ≠ aliasKey → b.target.own k = g.own k :=
  TopLevel.script_shadow (env:=⟨g,[]⟩) rfl fresh ext strict _

structure Live {S : Type} (h : Heap S) (calls : Callability) (ids : Parents)
    (gl i : ObjectId) (s : Site) : Prop where
  intrinsic : TemporalBuiltin.Live h calls ids gl i s.target
  parent : ∃ fn, ValueSlot h gl "Function" fn ∧ PrototypeSlot h fn ids.function
  separate : i ≠ gl ∧ ids.base ≠ gl ∧ ids.function ≠ gl

variable {S : Type} {h t : Heap S} {gl i j f : ObjectId} {ids : Parents} {calls : Callability}
  {p : Program} {x : String} {k : Key} {w e c : Bool} {s : Site}

theorem preserved (initial : HasSlot h gl aliasKey (slot .undef))
    (written : Published h t gl aliasKey (.object i))
    (bound : HasSlot h j k (.data (.object f) w e c)) :
    HasSlot t j k (.data (.object f) w e c) := by
  by_cases different : j = gl
  · subst j
    by_cases same : k = aliasKey
    · subst k
      obtain ⟨a,before,old⟩ := initial
      obtain ⟨b,node,got⟩ := bound
      cases Option.some.inj (before.symm.trans node)
      cases old.symm.trans got
    · exact written.retained same bound
  · obtain ⟨a,node,own⟩ := bound
    exact ⟨_,written.frame different node,own⟩

theorem preserved_path {path : Target}
    (initial : HasSlot h gl aliasKey (slot .undef))
    (written : Published h t gl aliasKey (.object i))
    (live : Paths h gl i path) : Paths t gl i path := by
  cases live with
  | now a => exact .now (preserved initial written a)
  | ctor a => exact .ctor (preserved initial written a)
  | method a b => exact .method (preserved initial written a) (preserved initial written b)
  | member a b c =>
    exact .member (preserved initial written a) (preserved initial written b)
      (preserved initial written c)
  | instanceProto a b => exact .instanceProto (preserved initial written a) (preserved initial written b)

theorem Live.after (live : Live h calls ids gl i s)
    (initial : HasSlot h gl aliasKey (slot .undef))
    (written : Published h t gl aliasKey (.object i)) : Live t calls ids gl i s := by
  obtain ⟨⟨path,chain,distinct,callable,⟨o,node,rest⟩⟩,⟨fn,global,proto⟩,apart⟩ := live
  obtain ⟨a,b,left,stop,missing,absent,right,parent,tag⟩ := chain
  exact ⟨⟨preserved_path initial written path,
    ⟨a,b,written.frame apart.2.1 left,stop,missing,absent,written.frame apart.2.2 right,parent,tag⟩,
    distinct,callable,⟨o,written.frame apart.1 node,rest⟩⟩,
    ⟨fn,preserved initial written global,preserved initial written proto⟩,apart⟩

theorem initialize_alias (d : Declared h gl p) (live : Live h calls ids gl i p.site) :
    ∃ t, Assigned h t gl i p ∧ Live t calls ids gl i p.site := by
  cases alias : p.alias with
  | false => exact ⟨h,by rw [Assigned,alias];rfl,live⟩
  | true =>
    obtain ⟨t,written⟩ := IntrinsicOwn.publish (d alias) (.object i)
    refine ⟨t,?_,live.after (d alias) written⟩
    rw [Assigned,alias]
    exact ⟨written, written.ready.read⟩
end JsProof.Test262.MethodBuiltin
