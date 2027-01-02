// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Info.scala398, StatsCollector.scala179–181, Gobra.scala98–137.
// Dormant request ownership of the actual deferred Stats holder. The
// actual source task-finished event remains the outer verification's.
// No table of retired requests or new reporter is introduced.
package reporting

import "gobra-direct/util"

// ScopedStatsTaskLifetime is allocated once on the actual scoped Check
// launch for its source config.taskName and exact existing reporter.
// Only a concrete existing StatsCollector consumes this holder. For a
// direct non-Stats reporter the source message's other lazy projections
// still work; an unverified forwarding wrapper cannot acquire a holder.
type ScopedStatsTaskLifetime struct {
    collector *StatsCollector
    taskName string
    retired bool // protected by this exact collector's typeInfoMu
}

func NewScopedStatsTaskLifetime(reporter GobraReporter,taskName string) *ScopedStatsTaskLifetime {
    collector,_:=reporter.(*StatsCollector)
    return &ScopedStatsTaskLifetime{collector:collector,taskName:taskName}
}
func (t *ScopedStatsTaskLifetime) MatchesReporter(reporter GobraReporter,taskName string) bool {
    if t==nil||t.taskName!=taskName{return false}
    collector,concrete:=reporter.(*StatsCollector)
    if t.collector==nil{return !concrete}
    return concrete&&collector==t.collector
}

// The actual selected CLI reporter implementations do not retain a
// GobraMessage or any of its lazy thunks beyond Report's return:
// Reporter.scala24–26 Noop;29–35 StdIO (known concrete level);
// 37–end FileWriter, whose writes and lazy content/render calls are
// synchronous. A user implementation or forwarding wrapper is not
// evidence for this source lifetime, even if its Name matches.
func (s *StatsCollector) scopedSourceReporterDoesNotRetainMessages()bool{
    if s==nil{return false}
    switch r:=s.reporter.(type){
    case noopReporter:return true
    case StdIOReporter:
        _,known:=r.Level.(reporterLevel)
        return known
    case FileWriterReporter:return true
    default:return false
    }
}

// This is only the concrete report-holder retirement observation, not
// authority to retire it. The actual outer caller must already have
// joined all source report-producing pipeline/backend/Check bodies and
// observed its real TaskFinished callback and outer producer drain.
// A retained custom reporter or any current task slot is unresolved.
func (t *ScopedStatsTaskLifetime) SourceReportsRetired()bool{
    if t==nil||t.collector==nil||!t.collector.scopedSourceReporterDoesNotRetainMessages(){return false}
    c:=t.collector
    c.typeInfoMu.Lock()
    defer c.typeInfoMu.Unlock()
    if !t.retired{return false}
    _,present:=c.typeInfos.Load(t.taskName)
    return !present
}

type scopedStatsStoredProjection struct {
    lifetime *ScopedStatsTaskLifetime
    projection DeferredStatsTaskProjection
}

// Called only with typeInfoMu held and this lifetime's exact collector.
// False collision is technical: ordinary or another scoped request's
// holder must not be displaced based on the same taskName alone.
func (s *StatsCollector) scopedStatsSlotAdmitted(t *ScopedStatsTaskLifetime) bool {
    old,found:=s.typeInfos.Load(t.taskName)
    if !found{return true}
    stored,ok:=old.(scopedStatsStoredProjection)
    return ok&&stored.lifetime==t
}

func (s *StatsCollector) storeScopedStatsTypeInfo(msg DeferredStatsTypeCheckSuccessReport) {
    lifetime:=msg.ScopedStatsTaskLifetime()
    if lifetime==nil||lifetime.collector!=s||lifetime.taskName!=msg.StatsTaskName() {
        util.Violation("scoped Stats success has no matching collector/task lifetime")
    }
    s.typeInfoMu.Lock()
    retired:=lifetime.retired
    admitted:=s.scopedStatsSlotAdmitted(lifetime)
    s.typeInfoMu.Unlock()
    if retired{return}
    if !admitted{util.Violation("scoped Stats success conflicts with another task lifetime")}

    // Preserve the actual source lazy thunk before insertion; never call
    // arbitrary report thunks under the collector lock. Recheck after the
    // thunk since task-finished or another owner can race its return.
    projection:=msg.DeferredStatsProjection()
    if projection==nil{util.Violation("scoped Stats success did not produce its actual holder")}
    installed:=false
    defer func(){if !installed{projection.RetireStatsTask()}}()
    s.typeInfoMu.Lock()
    defer s.typeInfoMu.Unlock()
    if lifetime.retired{return}
    if !s.scopedStatsSlotAdmitted(lifetime) {
        util.Violation("scoped Stats success conflicts with another task lifetime")
    }
    old,found:=s.typeInfos.Swap(lifetime.taskName,scopedStatsStoredProjection{lifetime:lifetime,projection:projection})
    installed=true
    if found {
        old.(scopedStatsStoredProjection).projection.RetireStatsTask()
    }
}

func (s *StatsCollector) retireScopedStatsTask(taskName string,lifetime *ScopedStatsTaskLifetime) {
    if lifetime==nil||lifetime.collector!=s||lifetime.taskName!=taskName {
        util.Violation("scoped task-finished has no matching collector/task lifetime")
    }
    s.typeInfoMu.Lock()
    defer s.typeInfoMu.Unlock()
    // Even an event before the first success closes the token. A late
    // success cannot resurrect this holder. Do not remove a newer or
    // unrelated request that owns another taskName slot occurrence.
    lifetime.retired=true
    if old,found:=s.typeInfos.Load(taskName);found {
        if stored,ok:=old.(scopedStatsStoredProjection);ok&&stored.lifetime==lifetime {
            s.typeInfos.Delete(taskName)
            stored.projection.RetireStatsTask()
        }
    }
}
