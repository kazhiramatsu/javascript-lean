import FlowTemporalInfinityRefine

/-!
The same variant order, computed field names, and both infinity signs
are retained. A computed loop uses the current array, and a fixed key
or absent option uses straight-line source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

open TemporalTables (choice choice_iff Implements sequence_iff each each_iff)

def FixedBatch (strict : Bool) (r : TemporalInvalid.Realm) (sym : SymbolId)
    (p : TemporalInfinity.Program) (i j : ObjectId) (sign : Sign) (k : Part)
    (opt : Option Text) (w t : World S) :=
  Sequence (Precise strict r sym p i j k sign opt) (trials p.site) w t

def FixedChoices (strict : Bool) (r : TemporalInvalid.Realm) (sym : SymbolId)
    (p : TemporalInfinity.Program) (i j : ObjectId) (sign : Sign) (k : Part) (w t : World S) :=
  Loop r p.options choiceValue (FixedBatch strict r sym p i j sign k) p.variants w t

def FixedKeys (strict : Bool) (r : TemporalInvalid.Realm) (sym : SymbolId)
    (p : TemporalInfinity.Program) (i j : ObjectId) (sign : Sign) (w t : World S) :=
  Loop r p.computed nameValue (FixedChoices strict r sym p i j sign) p.keys w t

def batch (strict : Bool) (r : TemporalInvalid.Realm) (sym : SymbolId)
    (p : TemporalInfinity.Program) (i j : ObjectId) (sign : Sign) (k : Part)
    (opt : Option Text) : Code S Unit :=
  Flow.Series.compile (trial strict r sym p i j k sign opt) (trials p.site)

def variants (strict : Bool) (r : TemporalInvalid.Realm) (sym : SymbolId)
    (p : TemporalInfinity.Program) (i j : ObjectId) (sign : Sign) (k : Part) : Code S Unit :=
  choice r p.options choiceValue (batch strict r sym p i j sign k) p.variants

def fields (strict : Bool) (r : TemporalInvalid.Realm) (sym : SymbolId)
    (p : TemporalInfinity.Program) (i j : ObjectId) (sign : Sign) : Code S Unit :=
  choice r p.computed nameValue (variants strict r sym p i j sign) p.keys

def both (strict : Bool) (r : TemporalInvalid.Realm) (sym : SymbolId)
    (p : TemporalInfinity.Program) (i j : ObjectId) : Code S Unit :=
  each r signValue (fields strict r sym p i j) signs

theorem batch_iff : Implements (S := S) (batch strict r sym p i j sign k)
    (FixedBatch strict r sym p i j sign k) :=
  fun {_ _ _ _} => sequence_iff (fun {_ _ _ _} => trial_iff)

theorem variants_iff : Implements (S := S) (variants strict r sym p i j sign)
    (FixedChoices strict r sym p i j sign) := fun {_ _ _ _} => choice_iff batch_iff

theorem computed_iff : Implements (S := S) (fields strict r sym p i j)
    (FixedKeys strict r sym p i j) := fun {_ _ _ _} => choice_iff variants_iff

theorem both_iff : Runs sys (both strict r sym p i j) w () t ↔
    ForEach r signValue (FixedKeys strict r sym p i j) signs w t := each_iff computed_iff

theorem batch_refines : Refines (S := S) (FixedBatch strict r sym p i j sign k)
    (Batch strict r sym p i j sign k) := fun {_ _ _} h => refines_series refines_trial h

theorem variants_refine : Refines (S := S) (FixedChoices strict r sym p i j sign)
    (Choices strict r sym p i j sign) := fun {_ _ _} h => refines_choice batch_refines h

theorem fields_refine : Refines (S := S) (FixedKeys strict r sym p i j)
    (Keys strict r sym p i j) := fun {_ _ _} h => refines_choice variants_refine h

theorem both_refine (ran : ForEach r signValue (FixedKeys strict r sym p i j) signs w t) :
    ForEach r signValue (Keys strict r sym p i j) signs w t ∧ w.extendsHeap t ∧ t.symbol = w.symbol :=
  refines_each fields_refine ran

end JsProof.Test262.TemporalInfinityComposition
