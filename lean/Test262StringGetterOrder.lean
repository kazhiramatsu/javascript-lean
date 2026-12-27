import Test262StringGetters

/-! A successful conversion has one of three paths. The symbol hook
uses the original receiver and a hint. Its absence enables the first
ordinary method. Only a non-callable or an object result can enable
the second ordinary method. All reads include [[Get]] derivations. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringGetter
open Objects
open Conversion (Hint IsPrimitive Attempts)
open Conversion.Exotic (absent argument FromObject)
open StringScripts (World primitiveKey)
open Values (Text Datum)

def Read (table : Table) (h : World) (i : ObjectId) (k : Key) (v : Objects.Value)
    (t : World) : Prop :=
  lookup table h i k = some (.normal v,t) ∧
    Get (call table) h i k (.object i) 3 (.normal v,t)

def Chosen (table : Table) (h : World) (i : ObjectId) (k : Key)
    (args : List Objects.Value) (v : Objects.Value) (t : World) : Prop :=
  ∃ fn u, Read table h i k fn u ∧ StringScripts.callable u fn = true ∧
    StringScripts.call u fn (.object i) args = some (.normal v,t)

def Skipped (table : Table) (h : World) (i : ObjectId) (k : Key) (t : World) : Prop :=
  ∃ fn u, Read table h i k fn u ∧
    ((StringScripts.callable u fn = false ∧ u = t) ∨
      StringScripts.callable u fn = true ∧ ∃ j,
        StringScripts.call u fn (.object i) [] = some (.normal (.object j),t))

inductive Ordered (table : Table) (h : World) (i : ObjectId) (hint : Hint)
    (v : Objects.Value) (t : World) : Prop where
  | symbol : Chosen table h i primitiveKey [argument (some hint)] v t → Ordered table h i hint v t
  | first : Read table h i primitiveKey m u → absent m = true →
      Chosen table u i hint.first [] v t → Ordered table h i hint v t
  | second : Read table h i primitiveKey m u → absent m = true →
      Skipped table u i hint.first mid → Chosen table mid i hint.second [] v t →
      Ordered table h i hint v t

variable {table : Table} {h t : World} {i : ObjectId} {k : Key} {hint : Hint}
    {v e : Objects.Value} {s : Text} {d : Datum} {es : List Strings.Event}

theorem chosen (ok : Attempts (operations table).conversion h i k (.normal (some v),t)) :
    Chosen table h i k [] v t := by
  obtain ⟨_,fn,u,seen,yes,ran⟩ := ok.accepted
  exact ⟨fn,u,⟨seen,lookup_sound (table:=table) seen⟩,yes,ran⟩

theorem skipped (ok : Attempts (operations table).conversion h i k (.normal none,t)) :
    Skipped table h i k t := by
  obtain ⟨fn,u,seen,why⟩ := ok.fallback
  exact ⟨fn,u,⟨seen,lookup_sound (table:=table) seen⟩,why⟩

theorem ordered (ok : FromObject (operations table).conversion (operations table).toPrimitive
    h i (some hint) (.normal v,t)) : Ordered table h i hint v t := by
  generalize eq : (Completion.normal v,t) = out at ok
  cases ok with
  | called seen _ yes ran =>
    have done := (Conversion.Exotic.conclude_value eq.symm).1
    rw [done] at ran
    exact .symbol ⟨_,_,⟨seen,lookup_sound (table:=table) seen⟩,yes,ran⟩
  | fallback seen yes ordinary =>
    subst out
    have read : Read table h i primitiveKey _ _ := ⟨seen,lookup_sound (table:=table) seen⟩
    rcases ordinary.accepted with first|⟨mid,first,second⟩
    · exact .first read yes (chosen first)
    · exact .second read yes (skipped first) (chosen second)
  | _ => cases eq

theorem rendered_in_order (ok : Strings.toText (operations table) h (.object i) =
    some (.normal s,t)) :
    ∃ v, IsPrimitive v ∧ Ordered table h i .string v t ∧
      StringScripts.codec.asText v = some (.normal s) := by
  cases Strings.coerce_iff.mp ok with
  | value converted rendered =>
    exact ⟨_,Conversion.Exotic.Converts.primitive converted,ordered converted,rendered⟩

theorem returned {m : Strings.Form} {args : List Objects.Value}
    (ok : (m.plan (.object i) args).run (operations table) h = some ⟨.normal d,t,es⟩) :
    ∃ s v, IsPrimitive v ∧ Ordered table h i .string v t ∧
      StringScripts.codec.asText v = some (.normal s) ∧
      m.Answer s d ∧ es = [.text (.object i) (.normal s)] := by
  obtain ⟨_,s,converted,_,answer,rfl⟩ := Strings.Form.normal_iff.mp ok
  obtain ⟨x,primitive,path,rendered⟩ := rendered_in_order converted
  exact ⟨s,x,primitive,path,rendered,answer,rfl⟩

theorem symbol_preempts (m : Strings.Form) (args : List Objects.Value)
    (failed : lookup table h i primitiveKey = some (.throwValue e,t)) :
    (m.plan (.object i) args).run (operations table) h =
      some ⟨.throwValue e,t,[.text (.object i) (.throwValue e)]⟩ :=
  m.throws args rfl (Strings.coerce_iff.mpr (.thrown (FromObject.thrown failed)))

theorem first_preempts (m : Strings.Form) (args : List Objects.Value)
    (first : lookup table h i primitiveKey = some (.normal v,u)) (empty : absent v = true)
    (failed : lookup table u i Conversion.toStringKey = some (.throwValue e,t)) :
    (m.plan (.object i) args).run (operations table) h =
      some ⟨.throwValue e,t,[.text (.object i) (.throwValue e)]⟩ :=
  m.throws args rfl (Strings.coerce_iff.mpr
    (.thrown (FromObject.fallback first empty (.thrown (.thrown failed)))))

end JsProof.Test262.StringGetter
