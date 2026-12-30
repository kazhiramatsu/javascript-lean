import Test262AnnexEscapeAscii
import Test262GeneratorMetaRealm
import ObjectStringConversion
import Test262AsyncFromSyncSyntax

/-!
Annex B globals are assumed present in the ordinary Script realm. Conversion of a primitive string leaves arbitrary heaps intact. Input and output strings must both fit the ECMAScript length limit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEscape
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (key fn hidden num str V)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)

inductive Native where
  | encode | decode
  deriving DecidableEq, Repr, Lean.ToExpr

def Native.name : Native → String
  | .encode => "escape"
  | .decode => "unescape"

def Native.apply : Native → Text → Text
  | .encode => escape
  | .decode => unescape

def Native.Rel : Native → Text → Text → Prop
  | .encode => Encodes
  | .decode => Decodes

theorem Native.iff {k : Native} {s t} : k.apply s = t ↔ k.Rel s t := by
  cases k
  · exact escape_iff
  · exact unescape_iff

def binding := Descriptor.data (.object 3) true false true
def global (k : Native) : Object :=
  {prototype := some 0,properties := [(key k.name,binding)]}

def initial (k : Native) : GeneratorMeta.World :=
  {helpers := .property
   slots := [(2,.plain),(3,.builtIn),(4,.ctor),(5,.plain),(6,.plain)]
   heap := ⟨[{},fn 0 "" 0,global k,fn 1 k.name 1,
     fn 1 "TypeError" 1 [hidden "prototype" (.object 5) false false],
     {prototype := some 0},{prototype := some 5}],()⟩}

def deny : Calls Unit := fun _ _ _ h => (.typeError,h)

structure Signature (k : Native) : Prop where
  search : Search (initial k).heap 2 (key k.name) 1 (some ⟨2,binding⟩)
  get : Get deny (initial k).heap 2 (key k.name) (.object 2) 1
    (.normal (.object 3),(initial k).heap)
  callable : ((initial k).role 3).callable = true
  arity : Get deny (initial k).heap 3 (key "length") (.object 3) 1
    (.normal (num 1),(initial k).heap)
  label : Get deny (initial k).heap 3 (key "name") (.object 3) 1
    (.normal (str k.name),(initial k).heap)
  constructible : ((initial k).role 3).constructible = false
  prototype : Get deny (initial k).heap 3 (key "prototype") (.object 3) 3
    (.normal .undef,(initial k).heap)

theorem signature (k : Native) : Signature k := by
  cases k <;> exact ⟨search_iff.mpr rfl,get_iff.mpr rfl,rfl,get_iff.mpr rfl,
    get_iff.mpr rfl,rfl,get_iff.mpr rfl⟩

def Converted (s : Text) :=
  ∀ {S : Type} (ops : Strings.Ops S) (h : Heap S),
    Strings.Coerced ops h (.primitive (.text s)) .string ops.codec.asText (.normal s,h)

theorem converted {s} (ok : Text.Representable s) : Converted s := by
  intro S ops h
  have render : ops.codec.asText (.primitive (.text s)) = some (.normal s) := by
    change (if Strings.allowed s then some (Completion.normal s) else none) = _
    exact ite_eq_left (Strings.allowed_iff.mpr ok)
  exact Strings.Coerced.value (Conversion.Exotic.run_iff.mp rfl) render

def check (k : Native) (s t : Text) :=
  Strings.allowed s && Strings.allowed t && decide (k.apply s = t)

structure Call (k : Native) (s t : Text) : Prop where
  available : Signature k
  input : Text.Representable s
  converted : Converted s
  result : k.Rel s t
  output : Text.Representable t

theorem check_iff {k s t} : check k s t = true ↔ Call k s t := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Strings.allowed_iff,Strings.allowed_iff,
    decide_eq_true_eq,Native.iff]
  exact ⟨fun h => ⟨signature _,h.1.1,converted h.1.1,h.2,h.1.2⟩,
    fun h => ⟨⟨h.input,h.output⟩,h.result⟩⟩

theorem Call.deterministic {k s t u} (a : Call k s t) (b : Call k s u) : t = u :=
  (Native.iff.mpr a.result).symm.trans (Native.iff.mpr b.result)

end JsProof.Test262.AnnexEscape
