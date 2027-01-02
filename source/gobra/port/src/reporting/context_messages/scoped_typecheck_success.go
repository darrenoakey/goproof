// Pinned Gobra Info.scala:398 and StatsCollector.scala:179,
// baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Dormant six-field scoped success report: the third source thunk has
// only its actual reporter projection, not a fabricated public TypeInfo.
package context_messages

import (
    "fmt"
    "slices"

    "gobra-direct/ast/frontend"
    "gobra-direct/reporting"
)

type ScopedTypeCheckSuccessMessage struct {
    inputs []string
    taskName string
    lifetime *reporting.ScopedStatsTaskLifetime
    owner func() reporting.DeferredStatsTaskProjection
    ast func() *frontend.PPackage
    erasedGhostCode func() string
    goifiedGhostCode func() string
}

func NewScopedTypeCheckSuccessMessage(inputs []string,taskName string,lifetime *reporting.ScopedStatsTaskLifetime,owner func()reporting.DeferredStatsTaskProjection,
    ast func()*frontend.PPackage,erasedGhostCode,goifiedGhostCode func()string,
) ScopedTypeCheckSuccessMessage {
    return ScopedTypeCheckSuccessMessage{inputs:slices.Clone(inputs),taskName:taskName,lifetime:lifetime,owner:owner,ast:ast,
        erasedGhostCode:erasedGhostCode,goifiedGhostCode:goifiedGhostCode}
}

func (ScopedTypeCheckSuccessMessage) Name() string {return "type_check_success_message"}
func (m ScopedTypeCheckSuccessMessage) GetInputs() []string {return slices.Clone(m.inputs)}
func (m ScopedTypeCheckSuccessMessage) GetAstFormatted() func()string {return func()string{return m.ast().Formatted()}}
func (m ScopedTypeCheckSuccessMessage) GetErasedGhostCode() func()string {return m.erasedGhostCode}
func (m ScopedTypeCheckSuccessMessage) GetGoifiedGhostCode() func()string {return m.goifiedGhostCode}
func (m ScopedTypeCheckSuccessMessage) StatsTaskName() string {return m.taskName}
func (m ScopedTypeCheckSuccessMessage) ScopedStatsTaskLifetime() *reporting.ScopedStatsTaskLifetime {return m.lifetime}
func (m ScopedTypeCheckSuccessMessage) DeferredStatsProjection() reporting.DeferredStatsTaskProjection {return m.owner()}
func (m ScopedTypeCheckSuccessMessage) String() string {
    return fmt.Sprintf("type_check_success_message(taskName=%s, files=%s)",m.taskName,reporting.VectorString(m.inputs))
}

var _ reporting.DeferredStatsTypeCheckSuccessReport = ScopedTypeCheckSuccessMessage{}
