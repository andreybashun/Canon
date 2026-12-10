package CanonMBSE {
    private import ScalarValues::*;

    doc /* MBSE mode 1; T-COR-01 v0.6, accepted research profiles only. No new
       mathematical guarantee, qualification, real aircraft or operational decision. */

    enum def Outcome {
        enum CERTIFIED_ADMIT;
        enum REPAIR;
        enum ENGINEER_CONTEXT;
    }

    item def EvidenceRef {
        attribute evidenceId : String;
        attribute gitBlobSha : String [0..1];
        attribute t_state : Integer [0..1];
        attribute t_known : Integer [0..1];
        attribute qualificationKnown : Boolean;
    }
    item def Identity {
        attribute aircraftId : String [0..1];
        attribute configurationId : String [0..1];
        attribute componentId : String [0..1];
        attribute surfaceId : String [0..1];
        attribute findingId : String [0..1];
    }
    item def SpatialRef {
        attribute treeId : String [0..1];
        attribute treeVersion : String [0..1];
        attribute frameId : String [0..1];
        attribute geometryVersion : String [0..1];
        attribute transformId : String [0..1];
        attribute paths : String [0..*];
        attribute errorUm : Integer [0..1];
    }
    item def Request {
        attribute requestId : String;
        attribute revision : String;
        attribute functional : String;
        attribute criterion : String [0..1];
        attribute N_cycles : Integer [0..1];
        attribute H_flight_hours : Real [0..1];
        attribute D_utc : String [0..1];
        attribute origin : String [0..1];
        attribute regimes : String [0..1];
        item identity : Identity;
        item spatial : SpatialRef;
    }
    item def ContextPacket {
        attribute outcome : Outcome;
        attribute authorization : Boolean;
        attribute repeatFlag : Boolean [0..1];
        attribute guarantee : String;
        attribute sorryReason : String;
        attribute sourceRef : String;
        item query : Request;
    }
    item def ReturnPacket {
        attribute originalRequest : String;
        attribute independentlyReviewed : Boolean;
        attribute newBasis : Boolean;
        attribute G1 : Boolean [0..1];
        attribute G2 : Boolean [0..1];
        attribute G3 : Boolean [0..1];
        attribute G4 : Boolean [0..1];
        attribute ready : Boolean;
        doc /* Ready requires independently confirmed G1-G4; unknown blocks.
        Packet cannot self-close PO. Atomic consumption and bounded execution OPEN. */
    }
    item def ModelRecord {
        attribute modelId : String;
        attribute revision : Integer;
        attribute t_state : Integer;
        attribute t_known : Integer;
        attribute valueStatus : String;
        attribute sufficient : Boolean [0..1];
        attribute functional : String;
        attribute guarantee : String;
        attribute evidenceIds : String [0..*];
        item identity : Identity;
        item spatial : SpatialRef;
    }
    item def DamageRecord :> ModelRecord {
        attribute corrosionLossUm : Integer [0..2];
    }
    item def StateRecord :> ModelRecord {
        attribute thicknessUm : Integer [0..2];
    }
    item def InterventionRecord {
        attribute eventId : String;
        attribute t_state : Integer;
        attribute t_known : Integer;
        attribute historicalModelId : String;
        attribute currentModelId : String;
        attribute beforeGeometry : String;
        attribute afterGeometry : String;
        attribute corrosionLossId : String;
        attribute removalLossId : String;
        attribute removalUm : Integer [0..2];
        attribute residualDamageStatus : String;
        item identity : Identity;
        item spatial : SpatialRef;
        ref item damage : DamageRecord;
        ref item currentState : StateRecord;
        doc /* One event, two different model roles. Same datum; after = before - removal.
        Corrosion already counted in before; no inference of original pit from after. */
    }
    port def QueryPort { out item packet : Request; }
    port def ContextPort { out item packet : ContextPacket; }
    port def ReturnPort { out item packet : ReturnPacket; }
    port def InterventionPort { out item packet : InterventionRecord; }
    part def ExternalInspector;
    part def DER;
    part def IST {
        doc /* V03/V13 preserve history, versions and repeat evidence. */
    }
    part def SRM;
    part def NRM;
    part def QuantitativeSS;
    part def SemanticSS;
    part def DigitalEngineer {
        port V10 : QueryPort;
        port V12 : ContextPort;
        port V17 : ~InterventionPort;
        port returnIn : ~ReturnPort;
        part inspector : ExternalInspector;
        part spatialLanguage : DER;
        part history : IST;
        part strength : SRM;
        part norms : NRM;
        part quantitative : QuantitativeSS;
        part semantics : SemanticSS;
    }
    part def ResponsibleEngineer {
        port V12 : ~ContextPort;
        port V17 : InterventionPort;
        port returnOut : ReturnPort;
    }
    part def EngineeringBoundary {
        part digital : DigitalEngineer;
        part engineer : ResponsibleEngineer;
        connect digital.V12 to engineer.V12;
        connect engineer.V17 to digital.V17;
        connect engineer.returnOut to digital.returnIn;
        doc /* 01 owns acceptance, 02 representation, 03 subject matter,
        04/05 guarantees, 06 execution. V01/V02/V03/V07/V08/V09/V11a/V11b/V13
        retained by the unchanged matrix and traceability registry. Vertical V15/V16 OPEN. */
    }

        requirement def R1 { doc /* Declare configuration, material, criticality, loads and diagnostic accessibility or proved hidden-state bound. See traceability.json for full source and OPEN status. */ }
    requirement def R2 { doc /* Qualified joint enclosure of depth, thickness, dangerous morphology and crack integrity without removing material for the original request. See traceability.json for full source and OPEN status. */ }
    requirement def R3 { doc /* Bound relevant history, regimes, reactivation and joint finite N/H/D; unknown age only with covered evolution. See traceability.json for full source and OPEN status. */ }
    requirement def R4 { doc /* Approved structural criterion, model applicability, trajectory coverage, quantitative and semantic guarantees. See traceability.json for full source and OPEN status. */ }
    requirement def R5 { doc /* Preserve identity, datum, versions, observations, history, repeat flag and evidence. See traceability.json for full source and OPEN status. */ }
    requirement def R6 { doc /* Joint witness of R1-R5 in one configuration, applicable procedure and authority. See traceability.json for full source and OPEN status. */ }
    requirement def HR1 { doc /* Maintain independent identity and revision of damage model, observation and uncertainty. See traceability.json for full source and OPEN status. */ }
    requirement def HR2 { doc /* Preserve nominal, before/after material state, spatial loss ledger and common datum. See traceability.json for full source and OPEN status. */ }
    requirement def HR3 { doc /* Preserve available pre-intervention observation and qualification; never delay mandatory safety work. See traceability.json for full source and OPEN status. */ }
    requirement def HR4 { doc /* Record actual event, before/after, separate removal, successor identity on replacement and retrospective revision. See traceability.json for full source and OPEN status. */ }
    requirement def HR5 { doc /* Cover temporal transitions, growth and reactivation; do not reset S1 clocks without grounds. See traceability.json for full source and OPEN status. */ }
    requirement def HR6 { doc /* Preserve joint spatial-temporal uncertainty, shared evidence, provenance, versions, refine-only and repeat. See traceability.json for full source and OPEN status. */ }
    requirement def Q_admit {
        doc /* One finite joint N/H/D request before cleaning. Nonempty covered
        X0 and T, accepted g_SR and procedure for all trajectories; REPAIR requires
        its own evidence. Unknown input remains ENGINEER_CONTEXT. */
    }
    requirement def Q_hist {
        doc /* Bound s_min on the same area and physical time, same basis.
        Nonempty covered states; new evidence and applicable transfer; strict improvement
        is an optional result, not an entry condition. Separate from Q_admit. */
    }
    requirement def NoAutomaticAdmit {
        doc /* Registration does not require return readiness. Return readiness permits
        a new bounded pass, not admission; absence of certificate is not REPAIR. */
    }

    action def BoundedPass {
        action inspectBasis;
        action finalizeResult;
        succession first inspectBasis then finalizeResult;
        doc /* Finite budget and reserved finalization; lack of proof -> ENGINEER_CONTEXT,
        no automatic retry. General termination and execution of budget OPEN. */
    }
    action def RegisterIntervention {
        action recordEvent;
        action preserveDamage;
        action preserveState;
        succession first recordEvent then preserveDamage;
        succession first recordEvent then preserveState;
        doc /* No dependence on returnReady; separate acquisition, no assumption of independent evidence. */
    }
    action def ExternalReturn {
        action independentlyReview;
        action evaluateGate;
        action retainContext;
        action permitBoundedPass;
        succession first independentlyReview then evaluateGate;
        doc /* Conditional outcomes: if independently established G1-G4 and fresh
        unconsumed basis, permitBoundedPass; otherwise retainContext.
        Branch guard/atomic execution intentionally OPEN, not an executable gate. */
    }

    item qAdmit : Request {
        attribute :>> requestId = "03-PIT-COMPLETION-01";
        attribute :>> revision = "v0.1";
        attribute :>> functional = "finite joint admission or separately justified repair";
        doc /* Concrete identity, N/H/D, origin, criterion and regimes UNKNOWN in source. */
    }
    item actualContext : ContextPacket {
        attribute :>> outcome = Outcome::ENGINEER_CONTEXT;
        attribute :>> authorization = false;
        attribute :>> guarantee = "none";
        attribute :>> sorryReason = "E1 geometry nonidentifiability within family; E2 insufficient evidence for Q";
        attribute :>> sourceRef = "context.json@da34cff18981dc5102cd2ee36c90bacefb02762c";
    }
    item actualReturn : ReturnPacket {
        attribute :>> originalRequest = "03-PIT-COMPLETION-01";
        attribute :>> independentlyReviewed = false;
        attribute :>> newBasis = false;
        attribute :>> ready = false;
    }

    package SyntheticIntervention {
        doc /* Two cells, integer micrometres; relative ticks only; not real data.
        Common identity TEST-A/TEST-CFG/TEST-PANEL/TEST-SURFACE/TEST-PIT,
        TEST-TREE/T1, TEST-MATERIAL-FRAME/G0, paths 0 and 1. */
        item D1 : DamageRecord {
            attribute :>> modelId = "D";
            attribute :>> revision = 1;
            attribute :>> t_state = 0;
            attribute :>> t_known = 0;
            attribute :>> valueStatus = "unknown";
            attribute :>> functional = "Q-damage-test";
            attribute :>> guarantee = "none";
        }
        item D2 : DamageRecord {
            attribute :>> modelId = "D";
            attribute :>> revision = 2;
            attribute :>> t_state = 0;
            attribute :>> t_known = 2;
            attribute :>> valueStatus = "assumed";
            attribute :>> sufficient = true;
            attribute :>> functional = "Q-damage-test";
            attribute :>> guarantee = "synthetic arithmetic only";
            attribute :>> corrosionLossUm = (200, 0);
            attribute :>> evidenceIds = ("O0", "E-pre");
        }
        item C1 : StateRecord {
            attribute :>> modelId = "C";
            attribute :>> revision = 1;
            attribute :>> t_state = 1;
            attribute :>> t_known = 1;
            attribute :>> valueStatus = "assumed";
            attribute :>> sufficient = true;
            attribute :>> functional = "Q-state-test";
            attribute :>> guarantee = "synthetic arithmetic only";
            attribute :>> thicknessUm = (700, 1000);
            attribute :>> evidenceIds = "E-post";
        }
        item I1 : InterventionRecord {
            attribute :>> eventId = "I1";
            attribute :>> t_state = 1;
            attribute :>> t_known = 1;
            attribute :>> historicalModelId = "D";
            attribute :>> currentModelId = "C";
            attribute :>> beforeGeometry = "G0";
            attribute :>> afterGeometry = "G1";
            attribute :>> corrosionLossId = "L-corrosion";
            attribute :>> removalLossId = "L-removal";
            attribute :>> removalUm = (100, 0);
            attribute :>> residualDamageStatus = "unknown";
        }
        dependency revisionHistory from D2 to D1;
        dependency historicalResult from D2 to I1;
        dependency currentResult from C1 to I1;
        doc /* tick0: D1 unknown. tick1: D1 unknown, I1 and C1 known,
        before/corrosion unknown. tick2: D2 and before/corrosion available;
        C1 unchanged. E-pre shared by D2/before/corrosion; E-post shared
        by C1/after. No independent duplicate evidence; joint sufficient UNKNOWN. */
    }
}
