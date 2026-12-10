package CanonKernel {
    private import ScalarValues::*;

    doc /* KerML 1.0 candidate projection: types, identity, references,
    revision dependency and separate state/knowledge time only. Not a general translation. */

    class ModelRecord {
        feature modelId : String;
        feature revision : Integer;
        feature t_state : Integer;
        feature t_known : Integer;
        feature componentId : String [0..1];
        feature datumId : String [0..1];
        feature evidenceIds : String [0..*];
    }
    class DamageRecord specializes ModelRecord {
        feature corrosionLossUm : Integer [0..2];
    }
    class StateRecord specializes ModelRecord {
        feature thicknessUm : Integer [0..2];
    }
    class InterventionRecord {
        feature eventId : String;
        feature t_state : Integer;
        feature t_known : Integer;
        feature componentId : String [0..1];
        feature datumId : String [0..1];
        feature damage : DamageRecord;
        feature currentState : StateRecord;
    }
    feature D1 : DamageRecord;
    feature D2 : DamageRecord;
    feature C1 : StateRecord;
    feature I1 : InterventionRecord;
    dependency revisionHistory from D2 to D1;
    dependency historicalResult from D2 to I1;
    dependency currentResult from C1 to I1;
    doc /* Values and guards are outside this minimal kernel projection.
    Matching names do not establish semantic equivalence or a Lean bridge. */
}
